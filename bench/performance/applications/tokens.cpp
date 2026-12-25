// Token-only CPU decoding with pinned llama.cpp. See GUIDE.md#llamacpp-token-sampling.
#include "llama.h"
extern "C" {
#include "kuno-choices.h"
}
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <random>
#include <string>
#include <vector>
#if defined(__ARM_NEON)
#include <arm_neon.h>
#endif

using U = uint64_t;
using Clock = std::chrono::steady_clock;
using Logits = std::vector<float>;
using Tokens = std::vector<llama_token>;
using Candidates = std::vector<llama_token_data>;
using View = llama_token_data_array;

constexpr int k = 40, block = 128, steps = 64;
constexpr float temperature = 0.8f, nucleus = 0.95f;
constexpr U grid = U(1) << 53;
enum Config { Top, Nucleus, Full };
enum Method { Stock, Pruned, Direct, Cpp, Kuno };
constexpr const char *configs[] = {"top40", "nucleus", "full"};
constexpr const char *methods[] = {"llama", "pruned", "direct", "cpp", "kuno"};
constexpr const char *prompts[] = {
    "Once upon a time, in a small village beside a forest,",
    "Why is the sky blue? asked the little girl. Her mother answered,",
    "The red train stopped at the station. Tom opened his bag and found"
};

// Inputs are finite or masked (-infinity), with at least one finite score.
static float maximum(const float *x, int n) {
#if defined(__ARM_NEON)
    if (n == block) {
        auto m = vld1q_f32(x);
        for (int i = 4; i < block; i += 4) m = vmaxq_f32(m, vld1q_f32(x+i));
        return vmaxvq_f32(m);
    }
#endif
    return *std::max_element(x, x+n);
}

// Each block with max >= cutoff witnesses a different candidate. Retain
// equality, and delegate any ambiguous winning order to the original sampler.
struct TopK {
    int n;
    Candidates data;
    Logits peaks, scratch;
    llama_sampler *top = llama_sampler_init_top_k(k);
    llama_sampler *extra = llama_sampler_init_top_k(k+1);
    int fallbacks = 0;
    explicit TopK(int n) : n(n), data(n), peaks((n+block-1)/block), scratch(peaks.size()) {}
    ~TopK() { llama_sampler_free(top); llama_sampler_free(extra); }
    View original(const float *x, bool full) {
        const size_t count = data.size();
        auto *rows = data.data();
        for (size_t i=0; i<count; ++i) rows[i] = {int(i), x[i], 0};
        View a{rows, count, -1, false};
        if (!full) llama_sampler_apply(top, &a);
        return a;
    }
    View compact(const float *x) {
        if (peaks.size() < k) return original(x, false);
        for (int i=0; i<n; i+=block) peaks[i/block] = maximum(x+i, std::min(n-i,block));
        std::copy(peaks.begin(), peaks.end(), scratch.begin());
        auto kth = scratch.begin()+k-1;
        std::nth_element(scratch.begin(), kth, scratch.end(), std::greater<float>());
        const float cut = *kth;
        size_t count = 0;
        for (int i=0; i<n; i+=block) {
            if (peaks[i/block] < cut) continue;
            for (int j=i; j<std::min(i+block,n); ++j)
                if (x[j] >= cut) data[count++] = {j, x[j], 0};
        }
        assert(count >= k);
        View a{data.data(), count, -1, false};
        llama_sampler_apply(extra, &a);
        for (size_t i=1; i<a.size; ++i) {
            if (a.data[i-1].logit == a.data[i].logit) {
                ++fallbacks;
                return original(x, false);
            }
        }
        a.size = k;
        return a;
    }
};

static U next_word(std::mt19937 &rng) {
    const U lo = rng();
    return lo | (U(rng()) << 32);
}

static size_t lookup(const U *cuts, size_t n, U word, bool generated) {
    if (!generated)
        return std::upper_bound(cuts, cuts+n, word >> 11) - cuts;
    U frame[KUNO_GEN_WEIGHTED_WORDS] = {grid, 0};
    frame[KUNO_GEN_WEIGHTED_SIZES] = n;
    frame[KUNO_GEN_WEIGHTED_PTRS] = reinterpret_cast<uintptr_t>(cuts);
    const auto r = kuno_gen_weighted(frame, &word, 1);
    assert(r.status == KUNO_GEN_WEIGHTED_INDEX && r.cursor == 1);
    assert(frame[KUNO_GEN_WEIGHTED_OUTPUT] <= n);
    return frame[KUNO_GEN_WEIGHTED_OUTPUT];
}

struct Sampler {
    Config config;
    Method method;
    TopK select;
    std::mt19937 rng;
    llama_sampler *dist;
    llama_sampler *temp = llama_sampler_init_temp(temperature);
    llama_sampler *top_p = llama_sampler_init_top_p(nucleus, 1);
    std::vector<double> sums;
    std::vector<U> cuts;
    Sampler(int n, Config c, Method m, unsigned seed)
        : config(c), method(m), select(n), rng(seed), dist(llama_sampler_init_dist(seed)),
          sums(n), cuts(n) {}
    ~Sampler() { llama_sampler_free(dist); llama_sampler_free(temp); llama_sampler_free(top_p); }

    // Keep unnormalized prefix sums through nucleus selection. Compute expf
    // once, normalize by the retained mass, omit the final implicit endpoint.
    void prepare(View &a, float p) {
        float peak = a.data[0].logit;
        if (!a.sorted)
            for (size_t i=1; i<a.size; ++i) peak = std::max(peak, a.data[i].logit);
        assert(std::isfinite(peak));
        double sum = 0;
        for (size_t i=0; i<a.size; ++i) {
            sum += std::exp(a.data[i].logit-peak);
            sums[i] = sum;
        }
        if (p < 1) {
            assert(a.sorted);
            a.size = 1 + (std::lower_bound(sums.begin(), sums.begin()+a.size, p*sum) - sums.begin());
            sum = sums[a.size-1];
        }
        for (size_t i=0; i+1<a.size; ++i)
            cuts[i] = U(std::ceil((sums[i]/sum)*grid));
    }

    llama_token sample(const float *x) {
        bool prune = config != Full && (method == Pruned || method == Cpp || method == Kuno);
        View a = prune ? select.compact(x) : select.original(x, config == Full);
        if (config == Nucleus) llama_sampler_apply(temp, &a);
        if (method == Stock || method == Pruned) {
            if (config == Nucleus) llama_sampler_apply(top_p, &a);
            llama_sampler_apply(dist, &a);
        } else {
            prepare(a, config == Nucleus ? nucleus : 1);
            a.selected = lookup(cuts.data(), a.size-1, next_word(rng), method != Cpp);
        }
        assert(a.selected >= 0 && size_t(a.selected) < a.size);
        return a.data[a.selected].id;
    }
};

// For live decoding, time the actual upstream entry point, including
// candidate construction. Prime its reusable storage and restore the seed.
static llama_sampler *upstream(llama_context *ctx, Config c, unsigned seed) {
    auto *chain = llama_sampler_chain_init(llama_sampler_chain_default_params());
    if (c != Full) llama_sampler_chain_add(chain, llama_sampler_init_top_k(k));
    if (c == Nucleus) {
        llama_sampler_chain_add(chain, llama_sampler_init_temp(temperature));
        llama_sampler_chain_add(chain, llama_sampler_init_top_p(nucleus, 1));
    }
    llama_sampler_chain_add(chain, llama_sampler_init_dist(seed));
    llama_sampler_sample(chain, ctx, -1);
    llama_sampler_reset(chain);
    return chain;
}

struct Model {
    llama_model *model;
    llama_context *ctx;
    llama_batch_ext *batch;
    int n, pos = 0;
    Tokens prompt;
    explicit Model(const char *filename) {
        llama_backend_init();
        auto mp = llama_model_default_params();
        mp.n_gpu_layers = 0;
        model = llama_model_load_from_file(filename, mp);
        assert(model);
        n = llama_vocab_n_tokens(llama_model_get_vocab(model));
        assert(n == 32000);
        auto cp = llama_context_default_params();
        cp.n_ctx = 256;
        cp.n_batch = 128;
        cp.n_threads = cp.n_threads_batch = 1;
        ctx = llama_init_from_model(model, cp);
        assert(ctx);
        batch = llama_batch_ext_init(ctx);
    }
    ~Model() {
        llama_batch_ext_free(batch);
        llama_free(ctx);
        llama_model_free(model);
        llama_backend_free();
    }
    void add(const llama_token *ids, int size) {
        llama_batch_ext_clear(batch);
        for (int i=0; i<size; ++i) {
            int idx = llama_batch_ext_add_token(batch, 0, ids[i]);
            assert(idx >= 0);
            llama_pos p = pos++;
            llama_batch_ext_set_pos(batch, idx, &p);
        }
        llama_batch_ext_set_output_logits(batch, size-1, true);
        int rc = llama_process(ctx, LLAMA_PROCESS_TYPE_DECODE, batch);
        assert(rc == 0);
    }
    void reset(int prompt_id) {
        std::string text = prompts[prompt_id];
        prompt.resize(128);
        int len = llama_tokenize(llama_model_get_vocab(model), text.data(), text.size(),
                                 prompt.data(), prompt.size(), true, true);
        assert(len > 0 && len+steps <= 256);
        llama_memory_clear(llama_get_memory(ctx), false);
        pos = 0;
        add(prompt.data(), len);
        llama_synchronize(ctx);
    }
    const float *logits() { return llama_get_logits_ith(ctx, -1); }
};

// Mirror the standard distribution instantiated by llama.cpp and count
// underlying calls. The library's private generator itself is opaque.
struct Counting : std::mt19937 {
    int calls = 0;
    result_type operator()() { ++calls; return std::mt19937::operator()(); }
};

static void checks(FILE *out) {
    Counting engine;
    std::mt19937 bits;
    for (int i=0; i<4096; ++i) {
        double u = std::uniform_real_distribution<double>(0,1)(engine);
        double v = std::ldexp(double(next_word(bits) >> 11), -53);
        assert(std::abs(u-v) <= 1.0/grid);
    }
    assert(engine.calls == 8192);
    const U cuts[] = {0, grid/2, grid/2, grid};
    for (U j : {U(0), grid/2-1, grid/2, grid-1})
        assert(lookup(cuts, 4, j<<11, true) == (j < grid/2 ? 1 : 3));
    assert(lookup(cuts, 0, 0, true) == 0);

    TopK a(32003), b(32003);
    Logits x(a.n);
    for (int t=0; t<100; ++t) {
        for (float &v : x) v = t == 0 ? -INFINITY : t & 1 ? bits()%12 : bits()%10000000;
        if (t == 0) x.back() = 0;
        auto full = a.original(x.data(), false), kept = b.compact(x.data());
        for (int i=0; i<k; ++i) assert(full.data[i].id == kept.data[i].id);
    }
    assert(b.fallbacks >= 51);
    auto *greedy = llama_sampler_init_temp(0);
    llama_token_data pair[] = {{0, -1, 0}, {1, 1, 0}};
    View both{pair, 2, -1, false};
    llama_sampler_apply(greedy, &both);
    assert(pair[0].logit == -INFINITY && pair[1].logit == 1);
    llama_sampler_free(greedy);

    Sampler host(k, Nucleus, Kuno, 42);
    host.prepare(both, 1);
    assert(lookup(host.cuts.data(), 1, 0, true) == 1);
    fprintf(out, "p,runner_up,peak,llama,reference,grid,p0_llama,p0_reference,second_retained,second_weight,tail_weight\n");
    for (float p : {nucleus, .999999f}) {
        for (int peak : {0, k-1}) {
            const float second = p == nucleus ? -2.94445f : -17.f;
            Candidates d(k);
            for (int i=0; i<k; ++i) d[i] = {i, i == peak ? 0.f : i == 1 ? second : -17.f, 0};
            View original{d.data(), k, -1, false};
            auto *sampler = llama_sampler_init_top_p(p, 1);
            llama_sampler_apply(sampler, &original);
            llama_sampler_free(sampler);
            // The report rechecks these weights with exact rational arithmetic.
            const double w = std::exp(second), tail = std::exp(-17.f), total = 1+w+38*tail;
            int expected = 1;
            double acc = 1;
            while (acc < p*total) acc += ++expected == 2 ? w : tail;
            d[0].logit = 0;
            d[1].logit = second;
            for (int i=2; i<k; ++i) d[i].logit = -17;
            View ordered{d.data(), k, -1, true};
            host.prepare(ordered, p);
            assert(int(ordered.size) == expected);
            fprintf(out, "%.9g,%.9g,%d,%zu,%d,%zu,%.10g,%.10g,%.10g,%a,%a\n",
                    p, second, peak, original.size, expected, ordered.size, original.data[0].p,
                    1/total, w/acc, w, tail);
        }
    }
}

// One trajectory per prompt, configuration and process, driven by stock
// llama.cpp. Paired timings replay these exact scores or decode afresh.
static std::vector<Logits> capture(Model &m, FILE *audit, int prompt, Config c, unsigned seed) {
    std::vector<Logits> trace;
    Sampler ref(m.n, c, Stock, seed), opt(m.n, c, Kuno, seed);
    m.reset(prompt);
    for (int i=0; i<steps; ++i) {
        auto *x = m.logits();
        trace.emplace_back(x, x+m.n);
        auto a = ref.select.original(x, c == Full);
        auto b = c == Full ? opt.select.original(x,true) : opt.select.compact(x);
        assert(a.size == b.size);
        for (size_t j=0; j<a.size; ++j) assert(a.data[j].id == b.data[j].id);
        if (c == Nucleus) {
            llama_sampler_apply(ref.temp, &a);
            llama_sampler_apply(opt.temp, &b);
            llama_sampler_apply(ref.top_p, &a);
        }
        opt.prepare(b, c == Nucleus ? nucleus : 1);
        llama_sampler_apply(ref.dist, &a);
        const llama_token token = a.data[a.selected].id;
        const auto word = next_word(opt.rng);
        const auto rank = lookup(opt.cuts.data(), b.size-1, word, true);
        assert(rank == lookup(opt.cuts.data(), b.size-1, word, false));
        assert(std::is_sorted(opt.cuts.begin(),opt.cuts.begin()+b.size-1));
        assert(b.size == 1 || opt.cuts[b.size-2] <= grid);
        fprintf(audit, "%s,%d,%d,%zu,%zu,%d,%d,%d,%llu,%zu,", configs[c], prompt, i,
                a.size, b.size, token, b.data[rank].id, opt.select.fallbacks,
                static_cast<unsigned long long>(word), rank);
        if (c == Nucleus) {
            for (int j=0; j<k; ++j)
                fprintf(audit, "%s%a", j ? " " : "", std::exp(b.data[j].logit-b.data[0].logit));
        }
        fputc('\n',audit);
        opt.select.fallbacks = 0;
        m.add(&token, 1);
    }
    llama_synchronize(m.ctx);
    return trace;
}

int main(int argc, char **argv) {
    assert(argc == 5);
    Model m(argv[1]);
    const int rounds = std::atoi(argv[2]), run = std::atoi(argv[3]);
    auto file = [&](const char *name) {
        FILE *f = std::fopen((std::string(argv[4])+"/"+name+".csv").c_str(), "w");
        assert(f);
        return f;
    };
    FILE *cases = file("cases"), *audit = file("audit"), *trials = file("trials");
    checks(cases);
    fclose(cases);
    fprintf(audit, "config,prompt,step,llama_size,kuno_size,llama_id,kuno_id,fallback,word,rank,weights\n");
    fprintf(trials, "config,prompt,stage,round,order,method,seed,us,fallbacks,ids\n");
    std::mt19937 order(4242+run);
    for (int prompt=0; prompt<3; ++prompt) for (Config c : {Top, Nucleus, Full}) {
        const unsigned base = 100000*run + 10000*prompt + 1000*c + 91;
        auto trace = capture(m, audit, prompt, c, base);
        std::vector<Method> arms{Stock, Cpp, Kuno};
        if (c != Full) arms.insert(arms.end(), {Pruned, Direct});
        for (int r=-2; r<rounds; ++r) for (bool decode : {false, true}) {
            std::shuffle(arms.begin(), arms.end(), order);
            int ix = 0;
            const unsigned seed = base+50+r;
            for (auto method : arms) {
                Sampler s(m.n, c, method, seed);
                std::array<llama_token,steps> ids;
                if (decode) m.reset(prompt);
                auto *chain = decode && method == Stock ? upstream(m.ctx, c, seed) : nullptr;
                auto start = Clock::now();
                for (int i=0; i<steps; ++i) {
                    ids[i] = chain ? llama_sampler_sample(chain, m.ctx, -1)
                                   : s.sample(decode ? m.logits() : trace[i].data());
                    if (decode) m.add(&ids[i],1);
                }
                if (decode) llama_synchronize(m.ctx);
                double us = std::chrono::duration<double,std::micro>(Clock::now()-start).count()/steps;
                if (chain) llama_sampler_free(chain);
                if (r<0) continue;
                fprintf(trials,"%s,%d,%s,%d,%d,%s,%u,%.8f,%d,", configs[c], prompt,
                        decode ? "decode" : "sample", r, ix++, methods[method], seed, us, s.select.fallbacks);
                for (int i=0; i<steps; ++i) fprintf(trials,"%s%d", i ? " " : "", ids[i]);
                fputc('\n',trials);
            }
        }
        fflush(trials);
    }
    fclose(trials);
    fclose(audit);
}

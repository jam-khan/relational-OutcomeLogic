// Workloads for the shared paired timing driver. Prepare all input tables
// before starting the timer. Every contender sees the same tape and ABI.
static const Work workloads[] = {
    {"fair", DEBIAS, UINT64_C(1)<<63, 0}, {"skew", DEBIAS, UINT64_C(1)<<61, 0},
    {"disk", DISK, 0, 0},
    {"ruin_8", RUIN, 8, 64}, {"ruin_32", RUIN, 32, 256},
    {"dense", DROPOUT, 1024, 7}, {"balanced", DROPOUT, 1024, 4},
    {"round_32", ROUNDING, 32, 0}, {"round_4096", ROUNDING, 4096, 0},
    {"stream_64", RESERVOIR, 64, 16}, {"stream_4096", RESERVOIR, 4096, 32},
    {"urn_32", URN, 64, 32}, {"urn_256", URN, 4096, 256},
    {"graph_64", WALK, 64, 16}, {"graph_8192", WALK, 8192, 128},
    {"bootstrap_31", BOOTSTRAP, 31, 31}, {"bootstrap_1023", BOOTSTRAP, 1023, 1023},
    {"particles_32", SYSTEMATIC, 32, 0}, {"particles_2048", SYSTEMATIC, 2048, 0},
};

static Word setup(const Work *w, Word rounds) {
    Word n = w->a;
    if (w->kind == WALK) {
        Word m = 0;
        q[0] = 0;
        for (Word i = 0; i < n; ++i) {
            for (Word j = 0; j < 1 + i%7; ++j) table[m++] = mix(i*7 + j + 1) % n;
            q[i+1] = m;
        }
    } else if (w->kind == SYSTEMATIC) {
        const Word ends[] = {0, 2, 7, 16};
        for (Word i = 0; i < n; ++i) q[i] = 16 * (i/4) + ends[i%4];
    } else if (w->kind == ROUNDING || w->kind == BOOTSTRAP) {
        for (Word i = 0; i < n; ++i) q[i] = mix(i+1);
    }
    return 0;
}

static Word repetitions(const Work *w) {
    switch (w->kind) {
        case DEBIAS: return CALLS/4;
        case DISK: return CALLS;
        case WALK: case URN: case RUIN: return CALLS/w->b;
        default: return CALLS/w->a;
    }
}

static Sample run(const Work *w, const Variant *v, Word calls, Word limit, Word seed, unsigned cost) {
    Word f[32] = {0}, n = w->a, b = w->b, used = 0, hash = 0;
    Word a0 = n, a1 = 0, a2 = 0, args = 1, outputs = 0;
    Word *size = f + v->sizes, *ptr = f + v->ptrs;
    switch (w->kind) {
        case DEBIAS: break;
        case DISK: args = 0; break;
        case RUIN: a0 = n/2; a1 = n; a2 = b; args = 3; break;
        case DROPOUT:
            a0 = b << 61; size[0] = outputs = n; ptr[0] = (uintptr_t)ids; break;
        case ROUNDING: case SYSTEMATIC:
            args = w->kind == SYSTEMATIC; a0 = 4;
            size[0] = size[1] = outputs = n;
            ptr[0] = (uintptr_t)q; ptr[1] = (uintptr_t)ids; break;
        case RESERVOIR:
            size[0] = outputs = b; ptr[0] = (uintptr_t)ids; break;
        case URN: a1 = n/3; a2 = b; args = 3; break;
        case WALK:
            a0 = 0; a1 = b; args = 2;
            size[0] = n+1; size[1] = q[n];
            ptr[0] = (uintptr_t)q; ptr[1] = (uintptr_t)table; break;
        case BOOTSTRAP:
            a0 = b; size[0] = n; ptr[0] = (uintptr_t)q; break;
    }
    for (Word i = 0; i < outputs; ++i) ids[i] = UINT64_MAX;
    Word start = nanos();
    for (Word k = 0; k < calls; ++k) {
        if (args) f[0] = a0;
        if (args > 1) f[1] = a1;
        if (args > 2) f[2] = a2;
        KunoResult r = v->call(f, tape + used, limit - used);
        require(r.status == 5 && r.cursor <= limit - used, "unexpected transfer exit");
        used += r.cursor;
        Word item = f[v->output];
        if (w->kind == DISK) item += f[v->output+2] << 32;
        if (outputs) item += ids[k % outputs];
        hash = hash * 31 + item;
    }
    Word elapsed = nanos() - start;
    for (Word i = 0; i < outputs; ++i) hash = hash * 31 + ids[i];
    sink = hash;
    return (Sample){used, hash, elapsed};
}

//! Paired benchmark. All Rust distributions run inside the timed Rust loop.
mod ffi;
use ffi::*;
use rand::{
    distr::{weighted::WeightedIndex, Distribution, Uniform},
    rngs::SmallRng,
    seq::{IteratorRandom, SliceRandom},
    RngCore, SeedableRng,
};
use rand_distr::{weighted::WeightedAliasIndex, Hypergeometric};
use std::{hint::black_box, time::Instant};

#[repr(C)]
struct Reply {
    status: u64,
    cursor: usize,
}
struct Kernel {
    run: unsafe extern "C" fn(*mut u64, *const u64, usize) -> Reply,
    words: usize,
    output: usize,
    sizes: usize,
    ptrs: usize,
}
include!(env!("KUNO_API"));

#[derive(Clone, Copy, PartialEq)]
enum Task {
    Bound,
    Weight,
    Shuffle,
    Subset,
    Urn,
}
use Task::*;
#[derive(Debug, Clone, Copy, PartialEq)]
enum Method {
    Kuno,
    Gsl,
    Numpy,
    Rand,
    Alias,
    Reduced,
    Index,
}
use Method::*;

struct Job {
    name: &'static str,
    task: Task,
    n: usize,
    k: usize,
    calls: usize,
    weights: Vec<u64>,
    units: Vec<u64>,
    direct: bool,
}
impl Job {
    fn new(name: &'static str, task: Task, n: usize, k: usize, calls: usize) -> Self {
        Self {
            name,
            task,
            n,
            k,
            calls,
            weights: vec![],
            units: vec![],
            direct: false,
        }
    }
    fn weighted(name: &'static str, block: [u64; 4], factor: u64, direct: bool) -> Self {
        let mut job = Self::new(name, Weight, 256, 0, 131072);
        job.units = block.repeat(64);
        job.weights = job.units.iter().map(|x| x * factor).collect();
        job.direct = direct;
        job
    }
    fn methods(&self) -> &'static [Method] {
        match self.task {
            Weight if self.direct => &[Kuno, Gsl, Rand, Alias, Reduced],
            Weight => &[Kuno, Gsl, Rand, Alias],
            Bound | Urn => &[Kuno, Gsl, Rand, Numpy],
            Shuffle => &[Kuno, Gsl, Rand],
            Subset => &[Kuno, Gsl, Rand, Index],
        }
    }
}

fn jobs() -> Vec<Job> {
    vec![
        Job::weighted("weighted_exact", [0, 2, 5, 9], 1 << 20, true),
        Job::weighted("weighted_retry", [0, 2, 5, 9], (1 << 53) + 1, true),
        // Total 2^35, gcd 1. Kuno uses its binary search here.
        Job::weighted(
            "weighted_wide",
            [1, (1 << 28) - 1, 1 << 26, 3 << 26],
            1,
            false,
        ),
        Job::new("bound_1000", Bound, 1000, 0, 131072),
        Job::new("bound_retry", Bound, (1 << 63) + 1, 0, 131072),
        Job::new("shuffle_64", Shuffle, 64, 0, 4096),
        Job::new("shuffle_4096", Shuffle, 4096, 0, 128),
        Job::new("subset_64_16", Subset, 64, 16, 4096),
        Job::new("subset_4096_32", Subset, 4096, 32, 128),
        Job::new("urn_64_32", Urn, 64, 32, 16384),
        Job::new("urn_4096_256", Urn, 4096, 256, 2048),
    ]
}

struct Tape<'a>(&'a [u64], usize);
impl RngCore for Tape<'_> {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let w = self.0[self.1];
        self.1 += 1;
        w
    }
    // Same conversion as SmallRng on 64-bit hosts.
    #[inline]
    fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        unreachable!()
    }
}

struct Sample {
    elapsed: u128,
    sum: u64,
    setup: u128,
}
const BUILDS: usize = 64;
fn prepare<T>(mut make: impl FnMut() -> T, setup: &mut u128) -> T {
    let start = Instant::now();
    for _ in 0..BUILDS {
        drop(black_box(make()));
    }
    *setup = start.elapsed().as_nanos();
    make()
}

// Structural checks and an independent first-moment check run before timing.
fn check(job: &Job, mut draw: impl FnMut() -> u64) -> u64 {
    let (mean, variance) = match job.task {
        Weight => {
            let total = job.units.iter().sum::<u64>() as f64;
            let moment = |p| {
                job.units
                    .iter()
                    .enumerate()
                    .map(|(i, w)| (i as f64).powi(p) * *w as f64)
                    .sum::<f64>()
                    / total
            };
            (moment(1), moment(2) - moment(1).powi(2))
        }
        Bound | Shuffle => ((job.n - 1) as f64 / 2., (job.n as f64).powi(2) / 12.),
        Subset => {
            let p = job.k as f64 / job.n as f64;
            (p, p * (1. - p))
        }
        Urn => (
            job.k as f64 / 2.,
            job.k as f64 * 0.25 * (job.n - job.k) as f64 / (job.n - 1) as f64,
        ),
    };
    let mut total = 0.;
    let mut fingerprint = 0u64;
    let trials = job.calls.min(32768);
    for _ in 0..trials {
        let x = draw() as usize;
        assert!(match job.task {
            Urn => x <= job.k,
            Subset => x <= 1,
            Weight => job.units[x] > 0,
            _ => x < job.n,
        });
        total += x as f64;
        fingerprint = fingerprint.rotate_left(11).wrapping_add(x as u64);
    }
    assert!(
        (total / trials as f64 - mean).abs() < 7. * (variance / trials as f64).sqrt(),
        "{}",
        job.name
    );
    fingerprint
}

fn batch(job: &Job, verify: bool, setup: u128, mut draw: impl FnMut() -> u64) -> Sample {
    if verify {
        return Sample {
            elapsed: 0,
            sum: check(job, draw),
            setup,
        };
    }
    let mut sum = 0u64;
    let start = Instant::now();
    for _ in 0..job.calls {
        sum = sum.wrapping_add(draw());
    }
    black_box(sum);
    Sample {
        elapsed: start.elapsed().as_nanos(),
        sum,
        setup,
    }
}

fn array_result(a: &[u64], job: &Job, verify: bool) -> u64 {
    black_box(a);
    if verify {
        let mut seen = vec![false; job.n];
        for &x in a {
            assert!(!seen[x as usize]);
            seen[x as usize] = true;
        }
        if job.task == Subset {
            return seen[0] as u64;
        }
    }
    a[0]
}

fn library<R: RngCore>(job: &Job, method: Method, rng: &mut R, verify: bool) -> Sample {
    let (n, k) = (job.n, job.k);
    let mut setup = 0;
    match (job.task, method) {
        (Weight, Rand | Reduced) => {
            let w = if method == Reduced {
                &job.units
            } else {
                &job.weights
            };
            let d = prepare(|| WeightedIndex::new(black_box(w)).unwrap(), &mut setup);
            batch(job, verify, setup, || d.sample(rng) as u64)
        }
        (Weight, Alias) => {
            let d = prepare(
                || WeightedAliasIndex::new(black_box(&job.units).clone()).unwrap(),
                &mut setup,
            );
            batch(job, verify, setup, || d.sample(rng) as u64)
        }
        (Weight, Gsl) => {
            let w: Vec<_> = job.units.iter().map(|&x| x as f64).collect();
            let d = prepare(|| Discrete::new(black_box(&w)), &mut setup);
            gsl(rng, |g| batch(job, verify, setup, || d.sample(g)))
        }
        (Bound, Rand) => {
            let d = Uniform::new(0u64, n as u64).unwrap();
            batch(job, verify, setup, || d.sample(rng))
        }
        (Bound, Gsl) => gsl(rng, |g| {
            batch(job, verify, setup, || unsafe {
                gsl_rng_uniform_int(g, n as u64)
            })
        }),
        (Bound, Numpy) => {
            let mut bg = numpy(rng);
            batch(job, verify, setup, || unsafe {
                random_bounded_uint64(&mut bg, 0, n as u64 - 1, 0, false)
            })
        }
        (Urn, Rand) => {
            let d = Hypergeometric::new(n as u64, n as u64 / 2, k as u64).unwrap();
            batch(job, verify, setup, || d.sample(rng))
        }
        (Urn, Gsl) => gsl(rng, |g| {
            batch(job, verify, setup, || unsafe {
                gsl_ran_hypergeometric(g, n as u32 / 2, n as u32 / 2, k as u32) as u64
            })
        }),
        (Urn, Numpy) => {
            let mut bg = numpy(rng);
            batch(job, verify, setup, || unsafe {
                random_hypergeometric(&mut bg, n as i64 / 2, n as i64 / 2, k as i64) as u64
            })
        }
        (Shuffle, Rand | Gsl) => {
            let mut a: Vec<_> = (0..n as u64).collect();
            if method == Rand {
                batch(job, verify, setup, || {
                    a.shuffle(rng);
                    array_result(&a, job, verify)
                })
            } else {
                gsl(rng, |g| {
                    batch(job, verify, setup, || {
                        unsafe { gsl_ran_shuffle(g, a.as_mut_ptr(), n, 8) }
                        array_result(&a, job, verify)
                    })
                })
            }
        }
        (Subset, Index) => batch(job, verify, setup, || {
            let indices = rand::seq::index::sample(rng, n, k);
            assert_eq!(indices.len(), k);
            if verify {
                let out: Vec<_> = indices.iter().map(|x| x as u64).collect();
                array_result(&out, job, true)
            } else {
                black_box(&indices).index(0) as u64
            }
        }),
        (Subset, Rand | Gsl) => {
            let mut out = vec![0u64; k];
            if method == Rand {
                batch(job, verify, setup, || {
                    assert_eq!((0..n as u64).choose_multiple_fill(rng, &mut out), k);
                    array_result(&out, job, verify)
                })
            } else {
                let src: Vec<_> = (0..n as u64).collect();
                gsl(rng, |g| {
                    batch(job, verify, setup, || {
                        let status =
                            unsafe { gsl_ran_choose(g, out.as_mut_ptr(), k, src.as_ptr(), n, 8) };
                        assert_eq!(status, 0);
                        array_result(&out, job, verify)
                    })
                })
            }
        }
        _ => unreachable!(),
    }
}

// Refill before a call and carry the unused suffix forward. A short tape
// aborts the experiment, so no retries or failed calls silently disappear.
struct Input<'a> {
    buf: &'a mut [u64],
    pos: usize,
    rng: SmallRng,
    used: usize,
}

impl Input<'_> {
    #[inline]
    fn run<const LIVE: bool>(&mut self, ker: &Kernel, f: &mut [u64], reserve: usize) {
        if LIVE && self.buf.len() - self.pos < reserve {
            let left = self.buf.len() - self.pos;
            self.buf.copy_within(self.pos.., 0);
            for w in &mut self.buf[left..] {
                *w = self.rng.next_u64();
            }
            self.pos = 0;
        }
        let words = &self.buf[self.pos..];
        let result = unsafe { (ker.run)(f.as_mut_ptr(), words.as_ptr(), words.len()) };
        assert_eq!(result.status, 5);
        assert!(result.cursor <= words.len());
        self.pos += result.cursor;
        self.used += result.cursor;
    }
}

fn table(job: &Job) -> Vec<u64> {
    let mut total = 0u64;
    if job.direct {
        let mut a = Vec::with_capacity(job.units.iter().sum::<u64>() as usize);
        for (i, &w) in job.units.iter().enumerate() {
            a.resize(a.len() + w as usize, i as u64);
        }
        a
    } else {
        job.units[..job.n - 1]
            .iter()
            .map(|&w| {
                total += w;
                total
            })
            .collect()
    }
}

fn kuno<const LIVE: bool>(job: &Job, src: &mut Input, verify: bool) -> Sample {
    let (n, k) = (job.n, job.k);
    let mut setup = 0;
    let (ker, mut data) = match job.task {
        Weight => (
            if job.direct { INVERSE } else { WEIGHTED },
            prepare(|| table(black_box(job)), &mut setup),
        ),
        Bound => (CACHED_BOUND, vec![]),
        Shuffle => (MUL_SHUFFLE, (0..n as u64).collect()),
        Subset => (RESERVOIR, vec![0; k]),
        Urn => (URN, vec![]),
    };
    let mut frame = vec![0; ker.words];
    if !data.is_empty() {
        frame[ker.sizes] = data.len() as u64;
        frame[ker.ptrs] = data.as_mut_ptr() as u64;
    }
    // The selected schedules may use the private scalar slots as scratch.
    match job.task {
        Bound | Weight => {
            let bound = if job.task == Weight {
                job.units.iter().sum()
            } else {
                n as u64
            };
            let cutoff = bound.wrapping_neg() % bound;
            let reserve = if cutoff == 0 { 1 } else { 64 };
            batch(job, verify, setup, || {
                frame[0] = bound;
                frame[1] = cutoff;
                src.run::<LIVE>(&ker, &mut frame, reserve);
                frame[ker.output]
            })
        }
        Shuffle | Subset => {
            let initial = if job.task == Shuffle { 1 } else { n as u64 };
            batch(job, verify, setup, || {
                frame[0] = initial;
                src.run::<LIVE>(&ker, &mut frame, n + 64);
                array_result(&data, job, verify)
            })
        }
        Urn => batch(job, verify, setup, || {
            frame[0] = n as u64;
            frame[1] = n as u64 / 2;
            frame[2] = k as u64;
            src.run::<LIVE>(&ker, &mut frame, k + 64);
            frame[ker.output]
        }),
    }
}

fn main() {
    let rounds: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut seeds = SmallRng::seed_from_u64(1213);
    let mut tape = vec![0; 1 << 20];
    let mut buffer = vec![0; 16384];
    println!("round,case,method,mode,calls,ns,words,checksum,build_ns");
    for job in jobs() {
        let methods = job.methods();
        for r in 0..=rounds {
            let verify = r == 0;
            let seed = seeds.next_u64();
            let mut rng = SmallRng::seed_from_u64(seed);
            for x in &mut tape {
                *x = rng.next_u64();
            }
            let mut results = Vec::new();
            for i in 0..methods.len() {
                let j = (r + i) % methods.len();
                let method = methods[if (r / methods.len()) % 2 == 0 {
                    j
                } else {
                    methods.len() - 1 - j
                }];
                let mut pair = vec![];
                let mut words = 0;
                for s in 0..2 {
                    let live = (r + i + s) % 2 == 1;
                    let mut rng = SmallRng::seed_from_u64(seed);
                    let sample = if method == Kuno {
                        let pos = if live { buffer.len() } else { 0 };
                        let mut src = Input {
                            buf: if live { &mut buffer } else { &mut tape },
                            pos,
                            rng,
                            used: 0,
                        };
                        let out = if live {
                            kuno::<true>(&job, &mut src, verify)
                        } else {
                            kuno::<false>(&job, &mut src, verify)
                        };
                        if s == 1 {
                            assert_eq!(words, src.used);
                        }
                        words = src.used;
                        out
                    } else if live {
                        library(&job, method, &mut rng, verify)
                    } else {
                        let mut src = Tape(&tape, 0);
                        let out = library(&job, method, &mut src, verify);
                        words = src.1;
                        out
                    };
                    pair.push((if live { "rng" } else { "tape" }, sample));
                }
                assert_eq!(pair[0].1.sum, pair[1].1.sum, "{} {method:?}", job.name);
                results.push((method, pair[0].1.sum, words));
                if !verify {
                    for (mode, sample) in pair {
                        println!(
                            "{r},{},{method:?},{mode},{},{},{words},{},{}",
                            job.name,
                            job.calls,
                            sample.elapsed,
                            sample.sum,
                            sample.setup as f64 / BUILDS as f64
                        );
                    }
                }
            }
            if matches!(job.task, Bound | Weight) {
                let get = |m| {
                    let &(_, s, w) = results.iter().find(|x| x.0 == m).unwrap();
                    (s, w)
                };
                assert_eq!(
                    get(Kuno),
                    get(if job.direct { Reduced } else { Rand }),
                    "{}",
                    job.name
                );
            }
        }
    }
}

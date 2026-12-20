//! Same row IDs, seeds and C batching for the three Kuno entries, GSL and rand.
#[allow(dead_code)]
mod ffi;
use ffi::{gsl, gsl_ran_shuffle, Tape};
use rand::{rngs::SmallRng, seq::SliceRandom, RngCore, SeedableRng};
use std::{hint::black_box, time::Instant};

#[repr(C)]
#[derive(Default, Clone, Copy)]
struct Epoch {
    ids: *mut u64,
    size: usize,
    next: usize,
    workers: usize,
    offset: usize,
    ready: u64,
}

extern "C" {
    fn epoch_init(e: &mut Epoch, ids: *mut u64, n: usize, rank: usize, workers: usize) -> i32;
    fn epoch_feed(e: &mut Epoch, words: *const u64, n: usize, used: &mut usize) -> i32;
    fn epoch_feed_rank(e: &mut Epoch, words: *const u64, n: usize, used: &mut usize) -> i32;
    fn epoch_feed_single(e: &mut Epoch, words: *const u64, n: usize, used: &mut usize) -> i32;
    fn epoch_batch(e: &mut Epoch, out: *mut u64, capacity: usize) -> usize;
}

#[derive(Clone, Copy, Debug)]
enum Method {
    Single,
    Division,
    Multiply,
    Gsl,
    Rust,
}
use Method::*;
const METHODS: [Method; 5] = [Single, Division, Multiply, Gsl, Rust];
const BATCH: usize = 64;

// Rows, replaying workers, words per Kuno call.
const JOBS: [(usize, usize, usize); 7] = [
    (64, 1, 32),
    (64, 1, 64),
    (4096, 1, 256),
    (4096, 1, 8),
    (4096, 1, 4096),
    (4097, 3, 127),
    (65536, 4, 1024),
];

#[derive(Default)]
struct Counts {
    used: usize,
    blocks: usize,
}

fn init(ids: &mut [u64], rank: usize, workers: usize) -> Epoch {
    let mut e = Epoch::default();
    assert_eq!(
        unsafe { epoch_init(&mut e, ids.as_mut_ptr(), ids.len(), rank, workers) },
        1
    );
    e
}

// Upstream consumes directly from the RNG or its prefilled counterpart.
fn upstream(m: Method, ids: &mut [u64], rng: &mut impl RngCore) {
    match m {
        Rust => ids.shuffle(rng),
        Gsl => gsl(rng, |g| unsafe {
            gsl_ran_shuffle(g, ids.as_mut_ptr(), ids.len(), 8)
        }),
        _ => unreachable!(),
    }
}

fn feed(m: Method, e: &mut Epoch, tape: &[u64], costs: &mut Counts) -> bool {
    let f = match m {
        Single => epoch_feed_single,
        Division => epoch_feed_rank,
        Multiply => epoch_feed,
        _ => unreachable!(),
    };
    let mut used = 0;
    let status = unsafe { f(e, tape.as_ptr(), tape.len(), &mut used) };
    assert!(status == 1 || (status == 0 && used == tape.len()));
    costs.used += used;
    costs.blocks += 1;
    status == 1
}

fn prefilled(m: Method, e: &mut Epoch, ids: &mut [u64], words: &[u64], costs: &mut Counts) {
    if matches!(m, Rust | Gsl) {
        let mut tape = Tape(words, 0);
        upstream(m, ids, &mut tape);
        costs.used += tape.1;
    } else {
        e.ids = ids.as_mut_ptr();
        assert!(feed(m, e, words, costs), "prefilled tape exhausted");
    }
}

fn live(
    m: Method,
    ids: &mut [u64],
    rank: usize,
    workers: usize,
    seed: u64,
    block: &mut [u64],
    costs: &mut Counts,
) -> Epoch {
    let mut e = init(ids, rank, workers);
    let mut rng = SmallRng::seed_from_u64(seed);
    if matches!(m, Rust | Gsl) {
        upstream(m, ids, &mut rng);
        e.ids = ids.as_mut_ptr();
        e.ready = 1;
    } else {
        loop {
            for w in block.iter_mut() {
                *w = rng.next_u64();
            }
            if feed(m, &mut e, block, costs) {
                break;
            }
        }
    }
    e
}

fn drain(e: &mut Epoch, mut accept: impl FnMut(&[u64])) {
    let mut out = [0; BATCH];
    loop {
        let got = unsafe { epoch_batch(e, out.as_mut_ptr(), BATCH) };
        if got == 0 {
            break;
        }
        accept(&out[..got]);
    }
}

fn fill(seed: u64, words: &mut [u64]) {
    let mut rng = SmallRng::seed_from_u64(seed);
    for w in words {
        *w = rng.next_u64();
    }
}

fn validate(m: Method, n: usize, workers: usize, chunk: usize) {
    let mut expected = vec![0; n];
    let mut e = init(&mut expected, 0, 1);
    let mut words = vec![0; n + 64];
    fill(1213, &mut words);
    let mut tape = Counts::default();
    prefilled(m, &mut e, &mut expected, &words, &mut tape);
    let mut all = Vec::new();
    for rank in 0..workers {
        let mut counts = Counts::default();
        let mut ids = vec![0; n];
        let mut e = live(
            m,
            &mut ids,
            rank,
            workers,
            1213,
            &mut vec![0; chunk],
            &mut counts,
        );
        assert_eq!(ids, expected);
        if counts.blocks > 0 {
            assert_eq!(counts.used, tape.used);
        }
        let mut rows = Vec::new();
        drain(&mut e, |batch| rows.extend_from_slice(batch));
        assert!(rows.iter().eq(expected.iter().skip(rank).step_by(workers)));
        all.extend(rows);
    }
    all.sort_unstable();
    assert!(all.into_iter().eq(0..n as u64));
}

fn measure(m: Method, n: usize, workers: usize, chunk: usize, round: usize, epoch: bool) {
    let reps = (131072 / (n * workers)).max(1);
    let seeds = (0..reps).map(|i| 1213 + ((round as u64) << 32) + i as u64);
    let mut counts = Counts::default();
    let mut ids = vec![0; n * reps];
    let elapsed = if epoch {
        let mut block = vec![0; chunk];
        let start = Instant::now();
        for (a, seed) in ids.chunks_exact_mut(n).zip(seeds) {
            for rank in 0..workers {
                let mut e = live(m, a, rank, workers, seed, &mut block, &mut counts);
                drain(&mut e, |batch| {
                    black_box(batch);
                });
            }
        }
        start.elapsed()
    } else {
        let mut words = vec![0; (n + 64) * reps];
        for (t, seed) in words.chunks_exact_mut(n + 64).zip(seeds) {
            fill(seed, t);
        }
        let mut states: Vec<_> = ids.chunks_exact_mut(n).map(|a| init(a, 0, 1)).collect();
        let start = Instant::now();
        for ((a, t), e) in ids
            .chunks_exact_mut(n)
            .zip(words.chunks_exact(n + 64))
            .zip(&mut states)
        {
            prefilled(m, e, a, t, &mut counts);
        }
        start.elapsed()
    };
    // Hash the full final permutation outside the timed interval in both modes.
    let hash = ids
        .iter()
        .fold(0u64, |h, &x| h.rotate_left(9).wrapping_mul(31) ^ x);
    let mode = if epoch { "epoch" } else { "shuffle" };
    println!(
        "{round},{mode},{n},{workers},{chunk},{m:?},{reps},{},{},{},{hash}",
        elapsed.as_nanos(),
        counts.used,
        counts.blocks
    );
}

fn main() {
    let rounds: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    for (n, w, c) in JOBS {
        for method in METHODS {
            validate(method, n, w, c);
        }
    }
    println!("round,mode,rows,workers,chunk,method,calls,ns,used,blocks,hash");
    for r in 0..rounds {
        for j in 0..JOBS.len() {
            let (n, w, c) = JOBS[(j + r) % JOBS.len()];
            for phase in 0..2 {
                let epoch = (r + phase) % 2 == 0;
                for i in 0..METHODS.len() {
                    let k = if r % 2 == 0 { i } else { METHODS.len() - 1 - i };
                    measure(METHODS[(k + r / 2 + j) % METHODS.len()], n, w, c, r, epoch);
                }
            }
        }
    }
}

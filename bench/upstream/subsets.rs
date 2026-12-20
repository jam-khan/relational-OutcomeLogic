//! Known-size subsets with either a prefilled tape or the same live SmallRng.
#[allow(dead_code)]
mod ffi;
use ffi::Tape;
use rand::{
    rngs::SmallRng,
    seq::{index, IteratorRandom},
    RngCore, SeedableRng,
};
use std::{hint::black_box, time::Instant};

#[repr(C)]
struct Reply {
    status: u64,
    cursor: usize,
}
type Entry = unsafe extern "C" fn(*mut u64, *const u64, usize) -> Reply;
extern "C" {
    fn kuno_gen_reservoir(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd_bits(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_partial_shuffle(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_reservoir_plain(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd_plain(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd_bits_plain(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_partial_shuffle_plain(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_reservoir_alt(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd_alt(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_floyd_bits_alt(f: *mut u64, t: *const u64, n: usize) -> Reply;
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Method {
    Reservoir,
    Scan,
    Bitmap,
    Complement,
    Stream,
    Index,
    ReservoirAlt,
    ScanAlt,
    BitmapAlt,
    Partial,
    ReservoirPlain,
    ScanPlain,
    BitmapPlain,
    PartialPlain,
}
use Method::*;
const METHODS: [Method; 9] = [
    Reservoir,
    Scan,
    Bitmap,
    Complement,
    Stream,
    Index,
    ReservoirAlt,
    ScanAlt,
    BitmapAlt,
];
const JOBS: [(usize, usize); 11] = [
    (64, 1),
    (64, 16),
    (64, 63),
    (4096, 32),
    (4096, 512),
    (4096, 2048),
    (4096, 4064),
    (65536, 64),
    (65536, 32768),
    (65536, 65504),
    (1_000_000, 100),
];

struct Sample {
    n: usize,
    k: usize,
    method: Method,
    buf: Vec<u64>,
    included: Vec<u64>,
    tickets: usize,
    flags: usize,
}

impl Sample {
    fn new(n: usize, k: usize, method: Method) -> Self {
        assert!(k <= n);
        let size = if method == Complement { n - k } else { k };
        let tickets = if matches!(method, Reservoir | ReservoirAlt | ReservoirPlain) {
            n - k
        } else {
            size
        };
        // Allocate the complete output and workspace in one operation.
        let (len, flags) = match method {
            Index => (0, 0),
            Partial | PartialPlain => (n, n),
            Bitmap | BitmapAlt | BitmapPlain | Complement => (size + 65 + n / 64, size + 64),
            _ => (size, size),
        };
        let mut buf = vec![0; len];
        if matches!(method, Bitmap | BitmapAlt | BitmapPlain | Complement) {
            for i in 0..64 {
                buf[size + i] = 1u64 << i;
            }
        }
        let included = vec![0; if method == Complement { k } else { 0 }];
        Self {
            n,
            k,
            method,
            buf,
            included,
            tickets,
            flags,
        }
    }

    fn call(&mut self, tape: &[u64]) -> Reply {
        let entry: Entry = match self.method {
            Reservoir => kuno_gen_reservoir,
            Scan => kuno_gen_floyd,
            Bitmap | Complement => kuno_gen_floyd_bits,
            ReservoirAlt => kuno_gen_reservoir_alt,
            ScanAlt => kuno_gen_floyd_alt,
            BitmapAlt => kuno_gen_floyd_bits_alt,
            Partial => kuno_gen_partial_shuffle,
            ReservoirPlain => kuno_gen_reservoir_plain,
            ScanPlain => kuno_gen_floyd_plain,
            BitmapPlain => kuno_gen_floyd_bits_plain,
            PartialPlain => kuno_gen_partial_shuffle_plain,
            _ => unreachable!(),
        };
        let mut f = [0u64; 14];
        f[0] = if matches!(self.method, Partial | PartialPlain) {
            // The input invariant costs an O(n) initialization even on reuse and retry.
            for (i, slot) in self.buf.iter_mut().enumerate() {
                *slot = i as u64;
            }
            (self.n - self.k) as u64
        } else {
            self.buf[self.flags..].fill(0);
            self.n as u64
        };
        f[6] = self.buf.len() as u64;
        f[7] = self.buf.as_mut_ptr() as u64;
        // The layout is checked against the generated header by subsets.py.
        unsafe { entry(f.as_mut_ptr(), tape.as_ptr(), tape.len()) }
    }

    fn ids(&mut self) -> &[u64] {
        if matches!(self.method, Partial | PartialPlain) {
            return &self.buf[self.n - self.k..];
        }
        if self.method != Complement {
            return &self.buf[..self.k];
        }
        // Enumerate the complement in increasing order, including in kernel time.
        let mut dst = self.included.iter_mut();
        for (i, &word) in self.buf[self.flags..].iter().enumerate() {
            let mut bits = !word;
            while bits != 0 {
                let row = i * 64 + bits.trailing_zeros() as usize;
                if row >= self.n {
                    break;
                }
                *dst.next().unwrap() = row as u64;
                bits &= bits - 1;
            }
        }
        assert_eq!(dst.len(), 0);
        &self.included
    }

    fn generate(&mut self, rng: &mut impl RngCore, words: &mut Vec<u64>) {
        words.clear();
        words.extend((0..self.tickets).map(|_| rng.next_u64()));
        loop {
            let result = self.call(words);
            assert_eq!(result.cursor, words.len());
            match result.status {
                5 => return,
                // On rejection keep the prefix and restart from the beginning.
                7 => words.push(rng.next_u64()),
                _ => panic!("invalid subset"),
            }
        }
    }
}

trait Feed: RngCore {
    fn run(&mut self, s: &mut Sample, words: &mut Vec<u64>);
}
impl Feed for Tape<'_> {
    fn run(&mut self, s: &mut Sample, _: &mut Vec<u64>) {
        let result = s.call(&self.0[self.1..]);
        assert_eq!(result.status, 5);
        self.1 += result.cursor;
    }
}
impl Feed for SmallRng {
    fn run(&mut self, s: &mut Sample, words: &mut Vec<u64>) {
        s.generate(self, words);
    }
}

struct Row {
    scores: [i16; 16],
    label: usize,
}

#[inline(never)]
fn correct(row: &Row) -> u64 {
    let mut best = 0;
    for i in 1..16 {
        if row.scores[i] > row.scores[best] {
            best = i;
        }
    }
    u64::from(best == row.label)
}

#[derive(Debug, Clone, Copy)]
enum Mode {
    Kernel,
    Generated,
    OneShot,
    Validation,
}
use Mode::*;

#[derive(Default)]
struct Counts {
    hash: u64,
    correct: u64,
}

fn sample<R: Feed>(
    s: &mut Sample,
    rng: &mut R,
    words: &mut Vec<u64>,
    rows: &[Row],
    mode: Mode,
    counts: &mut Counts,
    check: Option<&mut Vec<usize>>,
) {
    let k = s.k;
    let mut consume = |a: usize, b: usize| {
        counts.hash = counts.hash.rotate_left(13) ^ ((a as u64) << 32) ^ (b as u64);
    };
    if s.method == Index {
        let x = index::sample(rng, s.n, k);
        black_box(&x);
        consume(x.index(0), x.index(k - 1));
        if let Some(ids) = check {
            ids.extend(x.iter());
        }
        if matches!(mode, Validation) {
            counts.correct += x.iter().map(|i| correct(&rows[i])).sum::<u64>();
        }
    } else {
        if s.method == Stream {
            let got = (0..s.n as u64).choose_multiple_fill(rng, &mut s.buf);
            assert_eq!(got, k);
        } else {
            rng.run(s, words);
        }
        let x = black_box(s.ids());
        consume(x[0] as usize, x[k - 1] as usize);
        if let Some(ids) = check {
            ids.extend(x.iter().map(|&i| i as usize));
        }
        if matches!(mode, Validation) {
            counts.correct += x.iter().map(|&i| correct(&rows[i as usize])).sum::<u64>();
        }
    }
}

fn verify(mut s: Sample, seed: u64, tape: &[u64]) {
    let (mut a, mut b, mut words) = (Vec::new(), Vec::new(), Vec::new());
    let mut costs = Counts::default();
    let mut pre = Tape(tape, 0);
    sample(
        &mut s,
        &mut pre,
        &mut words,
        &[],
        Kernel,
        &mut costs,
        Some(&mut a),
    );
    sample(
        &mut s,
        &mut SmallRng::seed_from_u64(seed),
        &mut words,
        &[],
        Generated,
        &mut costs,
        Some(&mut b),
    );
    assert_eq!(a, b);
    a.sort_unstable();
    a.dedup();
    assert_eq!(a.len(), s.k);
    assert!(a[s.k - 1] < s.n);
    if s.method == Complement {
        let mut other = Sample::new(s.n, s.n - s.k, Bitmap);
        assert_eq!(other.call(tape).cursor, pre.1);
        let mut included = vec![true; s.n];
        for &i in other.ids() {
            included[i as usize] = false;
        }
        assert!(a.into_iter().eq((0..s.n).filter(|&i| included[i])));
    }
}

// Bounds 6 and 7 reject zero. Exercise both restart and scratch clearing.
fn check_rejection() {
    for method in [
        Scan,
        Bitmap,
        Complement,
        Reservoir,
        ScanAlt,
        BitmapAlt,
        ReservoirAlt,
        Partial,
        ReservoirPlain,
        ScanPlain,
        BitmapPlain,
        PartialPlain,
    ] {
        let k = if matches!(
            method,
            Complement | Reservoir | ReservoirAlt | ReservoirPlain
        ) {
            5
        } else {
            2
        };
        let mut s = Sample::new(7, k, method);
        let mut t = Tape(&[1, 0, 0, 1], 0);
        s.generate(&mut t, &mut Vec::new());
        assert_eq!(t.1, 4);
        let expected = match method {
            Complement => &[1, 2, 3, 4, 5][..],
            Reservoir | ReservoirAlt | ReservoirPlain => &[6, 1, 2, 3, 4][..],
            Partial | PartialPlain => &[0, 5][..],
            _ => &[0, 6][..],
        };
        assert_eq!(s.ids(), expected);
    }
}

// Keep this mirror small. The selection driver asks Lean to check every
// timed decision and the boundary cases before accepting measurements.
#[inline(never)]
fn select(n: usize, k: usize, extra: usize) -> Method {
    let bitmap = 65 + n / 64;
    let omissions = n.saturating_sub(k);
    if omissions < k {
        Reservoir
    } else if k <= 4 {
        Scan
    } else if n / 8 <= k && omissions <= extra {
        Partial
    } else if bitmap <= extra && k.checked_add(bitmap).is_some() {
        Bitmap
    } else if k <= 128 && k * k <= n {
        Scan
    } else {
        Reservoir
    }
}

fn check_policy() {
    for line in std::io::stdin().lines() {
        let v: Vec<usize> = line
            .unwrap()
            .split_whitespace()
            .map(|x| x.parse().unwrap())
            .collect();
        let [n, k, extra] = v[..] else {
            panic!("expected n k extra")
        };
        let method = select(n, k, extra);
        let scratch = match method {
            Partial => n - k,
            Bitmap => 65 + n / 64,
            _ => 0,
        };
        println!("{method:?} {scratch}");
    }
}

#[derive(Clone, Copy)]
enum Route {
    Fixed(Method),
    Dispatch(usize),
}
impl Route {
    fn resolve(self, n: usize, k: usize) -> Method {
        match self {
            Self::Fixed(m) => m,
            Self::Dispatch(extra) => select(black_box(n), black_box(k), black_box(extra)),
        }
    }
}

fn routes(n: usize, k: usize, experiment: bool) -> Vec<(String, Route)> {
    let fixed = |m| (format!("{m:?}"), Route::Fixed(m));
    if !experiment {
        return METHODS
            .into_iter()
            .filter(|m| k <= 4096 || !matches!(m, Scan | ScanAlt))
            .map(fixed)
            .collect();
    }
    let mut arms: Vec<_> = [
        Stream,
        Index,
        ReservoirPlain,
        Reservoir,
        BitmapPlain,
        Bitmap,
        PartialPlain,
        Partial,
    ]
    .into_iter()
    .map(fixed)
    .collect();
    if k <= 512 {
        arms.extend([fixed(ScanPlain), fixed(Scan)]);
    }
    let table = 65 + n / 64;
    for (name, cap) in [
        ("Tight", 0),
        ("Table", table),
        ("Dispatch", table.max(n - k)),
    ] {
        arms.push((name.into(), Route::Dispatch(cap)));
    }
    arms
}

// Repeated fixed-shape dispatch also gives a timing independent of kernel noise.
fn measure_selector(n: usize, k: usize, r: usize, batch: usize) {
    let extra = (65 + n / 64).max(n - k);
    let paths = [
        ("Fixed", Route::Fixed(select(n, k, extra))),
        ("Dispatch", Route::Dispatch(extra)),
    ];
    let calls = 16_384;
    for i in 0..2 {
        let (label, route) = paths[(r + batch + i) % 2];
        let start = Instant::now();
        for _ in 0..calls {
            black_box(route.resolve(n, k));
        }
        let ns = start.elapsed().as_nanos();
        println!("{r},{n},{k},Selector,{label},{calls},{ns},0,0,0");
    }
}

fn measure(n: usize, k: usize, rounds: usize, batch: usize, experiment: bool, rows: &[Row]) {
    let calls = if experiment {
        // Sparse methods need enough calls to resolve sub-microsecond costs.
        // Keep the same call count across arms, limiting the tape to 128 MiB.
        let sparse = (4096 / k).min(8_388_608 / n);
        let limit = if k <= 512 {
            2_000_000 / (k * k)
        } else {
            usize::MAX
        };
        (65536 / n).max(sparse).clamp(2, 1024).min(limit)
    } else {
        (32768 / n).clamp(2, 256).min((1_000_000 / (k * k)).max(1))
    };
    let mut tape = vec![0; n * calls * 2 + 4096];
    let mut words = Vec::with_capacity(n + 64);
    let mut methods: Vec<_> = routes(n, k, experiment)
        .into_iter()
        .map(|(name, route)| {
            let s = Sample::new(n, k, route.resolve(n, k));
            (name, route, s)
        })
        .collect();
    let count = methods.len();
    let modes = if experiment {
        &[Kernel, Generated, OneShot][..]
    } else {
        &[Kernel, Generated, OneShot, Validation][..]
    };
    for r in 0..rounds {
        let seed = 1414 + (((batch as u64) << 16 | r as u64) << 32) + (n * 65536 + k) as u64;
        let mut rng = SmallRng::seed_from_u64(seed);
        for w in &mut tape {
            *w = rng.next_u64();
        }
        if r == 0 {
            for (_, _, s) in &methods {
                verify(Sample::new(n, k, s.method), seed, &tape);
            }
        }
        if experiment {
            measure_selector(n, k, r, batch);
        }
        for phase in 0..modes.len() {
            let mode = modes[(phase + r + batch) % modes.len()];
            for i in 0..count {
                let j = if (r + batch) % 2 == 0 {
                    i
                } else {
                    count - i - 1
                };
                let (name, route, s) = &mut methods[(j + r / 2 + phase + batch) % count];
                let mut live = SmallRng::seed_from_u64(seed);
                let mut pre = Tape(&tape, 0);
                let mut counts = Counts::default();
                let start = Instant::now();
                match mode {
                    Kernel => {
                        for _ in 0..calls {
                            s.method = route.resolve(n, k);
                            sample(s, &mut pre, &mut words, rows, mode, &mut counts, None);
                        }
                    }
                    OneShot => {
                        for _ in 0..calls {
                            let mut fresh = Sample::new(n, k, route.resolve(n, k));
                            sample(
                                &mut fresh,
                                &mut live,
                                &mut Vec::new(),
                                rows,
                                mode,
                                &mut counts,
                                None,
                            );
                        }
                    }
                    _ => {
                        for _ in 0..calls {
                            s.method = route.resolve(n, k);
                            sample(s, &mut live, &mut words, rows, mode, &mut counts, None);
                        }
                    }
                }
                let ns = start.elapsed().as_nanos();
                println!(
                    "{r},{n},{k},{mode:?},{name},{calls},{ns},{},{},{}",
                    pre.1, counts.hash, counts.correct
                );
            }
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args[0] == "--policy" {
        return check_policy();
    }
    check_rejection();
    let rounds = args[0].parse().unwrap();
    println!("round,n,k,mode,method,calls,ns,used,hash,correct");
    if let Some(batch) = args.get(1) {
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let (n, k) = line.split_once(' ').unwrap();
            measure(
                n.parse().unwrap(),
                k.parse().unwrap(),
                rounds,
                batch.parse().unwrap(),
                true,
                &[],
            );
        }
    } else {
        let mut data = SmallRng::seed_from_u64(2026);
        let rows: Vec<_> = (0..JOBS.iter().map(|j| j.0).max().unwrap())
            .map(|_| Row {
                scores: std::array::from_fn(|_| data.next_u32() as i16),
                label: (data.next_u32() % 16) as usize,
            })
            .collect();
        for (n, k) in JOBS {
            measure(n, k, rounds, 0, false, &rows);
        }
    }
}

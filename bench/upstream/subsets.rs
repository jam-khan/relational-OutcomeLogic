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
        let tickets = if matches!(method, Reservoir | ReservoirAlt) {
            n - k
        } else {
            size
        };
        // Allocate the complete output and workspace in one operation.
        let (len, flags) = match method {
            Index => (0, 0),
            Bitmap | BitmapAlt | Complement => (size + 65 + n / 64, size + 64),
            _ => (size, size),
        };
        let mut buf = vec![0; len];
        if flags > size {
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
            _ => unreachable!(),
        };
        self.buf[self.flags..].fill(0);
        let mut f = [0u64; 14];
        f[0] = self.n as u64;
        f[6] = self.buf.len() as u64;
        f[7] = self.buf.as_mut_ptr() as u64;
        // The layout is checked against the generated header by subsets.py.
        unsafe { entry(f.as_mut_ptr(), tape.as_ptr(), tape.len()) }
    }

    fn ids(&mut self) -> &[u64] {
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
    ] {
        let k = if matches!(method, Complement | Reservoir | ReservoirAlt) {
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
            Reservoir | ReservoirAlt => &[6, 1, 2, 3, 4][..],
            _ => &[0, 6][..],
        };
        assert_eq!(s.ids(), expected);
    }
}

fn main() {
    check_rejection();
    let rounds: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut data = SmallRng::seed_from_u64(2026);
    let rows: Vec<_> = (0..JOBS.iter().map(|j| j.0).max().unwrap())
        .map(|_| Row {
            scores: std::array::from_fn(|_| data.next_u32() as i16),
            label: (data.next_u32() % 16) as usize,
        })
        .collect();
    println!("round,n,k,mode,method,calls,ns,used,hash,correct");
    for (n, k) in JOBS {
        let calls = (32768 / n).clamp(2, 256).min((1_000_000 / (k * k)).max(1));
        let mut tape = vec![0; n * calls * 2 + 4096];
        let mut words = Vec::with_capacity(n + 64);
        let mut methods: Vec<_> = METHODS
            .into_iter()
            .filter(|m| k <= 4096 || !matches!(m, Scan | ScanAlt))
            .map(|m| Sample::new(n, k, m))
            .collect();
        let count = methods.len();
        for r in 0..rounds {
            let seed = 1414 + (r as u64) * 0x100000000 + (n * 65536 + k) as u64;
            let mut rng = SmallRng::seed_from_u64(seed);
            for w in &mut tape {
                *w = rng.next_u64();
            }
            if r == 0 {
                for s in &methods {
                    verify(Sample::new(n, k, s.method), seed, &tape);
                }
            }
            for phase in 0..4 {
                let mode = [Kernel, Generated, OneShot, Validation][(phase + r) % 4];
                for i in 0..count {
                    let j = if r % 2 == 0 { i } else { count - i - 1 };
                    let s = &mut methods[(j + r / 2 + phase) % count];
                    let mut live = SmallRng::seed_from_u64(seed);
                    let mut pre = Tape(&tape, 0);
                    let mut counts = Counts::default();
                    let start = Instant::now();
                    match mode {
                        Kernel => {
                            for _ in 0..calls {
                                sample(s, &mut pre, &mut words, &rows, mode, &mut counts, None);
                            }
                        }
                        OneShot => {
                            for _ in 0..calls {
                                let mut fresh = Sample::new(n, k, s.method);
                                let mut block = Vec::new();
                                sample(
                                    &mut fresh,
                                    &mut live,
                                    &mut block,
                                    &rows,
                                    mode,
                                    &mut counts,
                                    None,
                                );
                            }
                        }
                        _ => {
                            for _ in 0..calls {
                                sample(s, &mut live, &mut words, &rows, mode, &mut counts, None);
                            }
                        }
                    }
                    let ns = start.elapsed().as_nanos();
                    println!(
                        "{r},{n},{k},{mode:?},{:?},{calls},{ns},{},{},{}",
                        s.method, pre.1, counts.hash, counts.correct
                    );
                }
            }
        }
    }
}

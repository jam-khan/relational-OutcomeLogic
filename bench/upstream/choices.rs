//! Matched SmallRng runs for weighted choice and speculative recovery.
#[allow(dead_code)]
mod ffi;
use rand::{
    distr::{weighted::WeightedIndex, Distribution},
    rngs::SmallRng,
    seq::SliceRandom,
    RngCore, SeedableRng,
};
use rand_distr::weighted::WeightedAliasIndex;
use std::{env, fs, hint::black_box, time::Instant};

#[repr(C)]
struct Reply {
    status: u64,
    cursor: usize,
}
type Entry = unsafe extern "C" fn(*mut u64, *const u64, usize) -> Reply;
extern "C" {
    fn kuno_gen_weighted(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_inverse(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_integer_alias(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_spec_cdf(f: *mut u64, t: *const u64, n: usize) -> Reply;
    fn kuno_gen_ranked(f: *mut u64, t: *const u64, n: usize) -> Reply;
}

struct Source(SmallRng, u64);
impl RngCore for Source {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.1 += 1;
        self.0.next_u64()
    }
    fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        unreachable!()
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Method {
    Cdf,
    Inverse,
    Alias,
    Index,
    RustAlias,
    Gsl,
    Delayed,
    Packed,
    Ranked,
}
use Method::*;

#[derive(Clone, Copy)]
struct Bound(u64, u64);
impl Bound {
    fn new(n: u64) -> Self {
        Self(n, n.wrapping_neg() % n)
    }
    fn get(self, src: &mut Source) -> u64 {
        loop {
            let z = src.next_u64() as u128 * self.0 as u128;
            if z as u64 >= self.1 {
                return (z >> 64) as u64;
            }
        }
    }
}

fn total(w: &[u64]) -> Option<u64> {
    w.iter()
        .try_fold(0u64, |s, &x| s.checked_add(x))
        .filter(|&t| t > 0)
}

fn gcd(mut x: u64, mut y: u64) -> u64 {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

fn factor(w: &[u64]) -> u64 {
    let mut d = 0;
    for &x in w {
        d = gcd(d, x);
        if d == 1 {
            break;
        }
    }
    d
}

// Same stack discipline as Kuno.Alias.build. Subtract the deficit, avoiding
// an overflowing addition even for inputs right at the machine limit.
fn alias(w: &[u64]) -> Option<(Bound, Vec<u64>)> {
    let t = total(w)?;
    let n = w.len() as u64;
    let bound = Bound::new(n.checked_mul(t)?);
    let mut a = Vec::with_capacity(w.len().checked_mul(3)?.checked_add(1)?);
    let (mut small, mut large) = (Vec::with_capacity(w.len()), Vec::with_capacity(w.len()));
    a.push(n);
    for (i, &weight) in w.iter().enumerate().rev() {
        let x = weight * n;
        (if x < t { &mut small } else { &mut large }).push((i as u64, x));
    }
    while !small.is_empty() && !large.is_empty() {
        let (i, x) = small.pop().unwrap();
        let (j, y) = large.pop().unwrap();
        a.extend_from_slice(&[x, i, j]);
        let rest = y - (t - x);
        (if rest < t { &mut small } else { &mut large }).push((j, rest));
    }
    for (i, x) in small.into_iter().chain(large).rev() {
        assert_eq!(x, t);
        a.extend_from_slice(&[t, i, i]);
    }
    Some((bound, a))
}

fn audit(w: &[u64], a: &[u64]) {
    let t = total(w).unwrap();
    let mut mass = vec![0u128; w.len()];
    assert_eq!((a[0] as usize, a.len()), (w.len(), w.len() * 3 + 1));
    for c in a[1..].chunks_exact(3) {
        assert!(c[0] <= t);
        mass[c[1] as usize] += c[0] as u128;
        mass[c[2] as usize] += (t - c[0]) as u128;
    }
    for (x, &y) in mass.into_iter().zip(w) {
        assert_eq!(x, y as u128 * w.len() as u128);
    }
}

const CAP: u64 = 32768;
enum Table {
    Kuno(Entry, Bound, Vec<u64>, u64),
    Search(WeightedIndex<u64>),
    Walker(WeightedAliasIndex<u64>),
    Discrete(ffi::Discrete),
}

impl Table {
    fn new(m: Method, w: &[u64]) -> Self {
        match m {
            Cdf => {
                let mut t = 0u64;
                let mut a = Vec::with_capacity(w.len() - 1);
                for (i, x) in w.iter().enumerate() {
                    t = t.checked_add(*x).unwrap();
                    if i + 1 < w.len() {
                        a.push(t);
                    }
                }
                Self::Kuno(kuno_gen_weighted, Bound::new(t), a, 1)
            }
            Inverse => {
                let d = factor(w);
                let n = total(w).unwrap() / d;
                assert!(n <= CAP);
                let mut a = Vec::with_capacity(n as usize);
                for (i, &x) in w.iter().enumerate() {
                    a.resize(a.len() + (x / d) as usize, i as u64);
                }
                Self::Kuno(kuno_gen_inverse, Bound::new(n), a, d)
            }
            Alias => {
                let (bound, a) = alias(w).unwrap();
                Self::Kuno(kuno_gen_integer_alias, bound, a, 1)
            }
            Index => Self::Search(WeightedIndex::new(w).unwrap()),
            RustAlias => Self::Walker(WeightedAliasIndex::new(w.to_vec()).unwrap()),
            Gsl => Self::Discrete(ffi::Discrete::new(
                &w.iter().map(|&x| x as f64).collect::<Vec<_>>(),
            )),
            _ => unreachable!(),
        }
    }

    fn bytes(&self, n: usize) -> usize {
        match self {
            Self::Kuno(_, _, a, _) => 8 * a.len(),
            Self::Search(_) => 8 * (n - 1),
            Self::Walker(_) => 12 * n,
            Self::Discrete(_) => 16 * n,
        }
    }

    // Adjacent swap. One CDF boundary changes, and only the two runs in the
    // inverse can change. Its gcd and the total stay fixed.
    fn swap(&mut self, m: Method, w: &[u64], i: usize) {
        match self {
            Self::Search(d) => d.update_weights(&[(i, &w[i]), (i + 1, &w[i + 1])]).unwrap(),
            Self::Kuno(_, _, a, _) if m == Cdf => a[i] = a[i - 1] + w[i],
            Self::Kuno(_, _, a, d) if m == Inverse => {
                let start = a.partition_point(|x| *x < i as u64);
                let mid = start + (w[i] / *d) as usize;
                let end = mid + (w[i + 1] / *d) as usize;
                a[start..mid].fill(i as u64);
                a[mid..end].fill((i + 1) as u64);
            }
            _ => *self = Self::new(m, w),
        }
    }

    fn sample(&self, rng: &mut Source, draws: usize) -> u64 {
        let mut sum = 0u64;
        match self {
            Self::Kuno(entry, bound, a, _) => {
                let mut frame = [0u64; 13];
                frame[7] = a.len() as u64;
                frame[8] = a.as_ptr() as u64;
                for _ in 0..draws {
                    loop {
                        frame[0] = bound.0;
                        frame[1] = bound.1;
                        let word = rng.next_u64();
                        let r = unsafe { entry(frame.as_mut_ptr(), &word, 1) };
                        assert_eq!(r.cursor, 1);
                        if r.status == 6 {
                            continue;
                        }
                        assert_eq!(r.status, 5);
                        sum = sum.wrapping_add(frame[9]);
                        break;
                    }
                }
            }
            Self::Search(d) => {
                for _ in 0..draws {
                    sum += d.sample(rng) as u64;
                }
            }
            Self::Walker(d) => {
                for _ in 0..draws {
                    sum += d.sample(rng) as u64;
                }
            }
            Self::Discrete(d) => ffi::gsl(rng, |g| {
                for _ in 0..draws {
                    sum += d.sample(g);
                }
            }),
        }
        sum
    }
}

struct Recovery<'a> {
    q: &'a [u64],
    p: &'a [u64],
    proposal: Vec<u64>,
    surplus: Vec<u64>,
    base: Vec<u64>,
    first: Bound,
    width: Bound,
}
impl<'a> Recovery<'a> {
    fn new(m: Method, q: &'a [u64], p: &'a [u64]) -> Self {
        let n = q.len();
        let (mut sum, mut extra, mut missing) = (0u64, 0u64, 0u64);
        let mut proposal = Vec::with_capacity(n);
        let mut surplus = Vec::with_capacity(n);
        let mut base = if m == Ranked {
            Vec::with_capacity(n)
        } else {
            Vec::new()
        };
        for (&x, &y) in q.iter().zip(p) {
            sum = sum.checked_add(x).unwrap();
            extra = extra.checked_add(y.saturating_sub(x)).unwrap();
            if m == Ranked {
                base.push(missing);
            }
            missing += x.saturating_sub(y);
            proposal.push(sum);
            surplus.push(extra);
        }
        assert_eq!(extra, missing);
        let w = extra.max(1);
        let b = if m == Packed {
            sum.checked_mul(w).unwrap()
        } else {
            sum
        };
        Self {
            q,
            p,
            proposal,
            surplus,
            base,
            first: Bound::new(b),
            width: Bound::new(w),
        }
    }
    fn sample(&self, m: Method, src: &mut Source, draws: usize, check: bool) -> (u64, u64) {
        let mut f = [0u64; 17];
        let (ptr, entry): (usize, Entry) = if m == Ranked {
            (11, kuno_gen_ranked)
        } else {
            (10, kuno_gen_spec_cdf)
        };
        let arrays = [self.q, self.p, &self.surplus, &self.base];
        for i in 0..ptr - 7 {
            f[7 + i] = arrays[i].len() as u64;
            f[ptr + i] = arrays[i].as_ptr() as u64;
        }
        let (mut sum, mut accepted) = (0u64, 0u64);
        for _ in 0..draws {
            let word = self.first.get(src);
            let (rank, mut v) = if m == Packed {
                (word / self.width.0, word % self.width.0)
            } else {
                (word, 0)
            };
            let x = self.proposal.partition_point(|&z| z <= rank);
            let u = rank - (self.proposal[x] - self.q[x]);
            if m == Delayed && u >= self.p[x] {
                v = self.width.get(src);
            }
            f[0] = x as u64;
            f[1] = u;
            f[2] = v;
            let r = unsafe { entry(f.as_mut_ptr(), std::ptr::null(), 0) };
            assert!(r.cursor == 0 && (r.status == 5 || r.status == 6));
            let out = f[ptr * 2 - 7];
            if check {
                let yes = u < self.p[x];
                assert_eq!(yes, r.status == 5);
                let expected = if yes {
                    x
                } else {
                    if m == Ranked {
                        v = self.base[x] + (u - self.p[x]);
                    }
                    self.surplus.partition_point(|&z| z <= v)
                };
                assert_eq!(out as usize, expected);
            }
            sum += out;
            accepted += (r.status == 5) as u64;
        }
        (sum, accepted)
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Mode {
    Build,
    Hot,
    Total,
    Update,
}
use Mode::*;

struct Trial<'a> {
    case: &'a str,
    round: usize,
    mode: Mode,
    draws: usize,
    repeats: usize,
    method: Method,
}

impl Trial<'_> {
    fn source(&self) -> Source {
        Source(SmallRng::seed_from_u64(1516 + self.round as u64), 0)
    }
    fn finish(&self, elapsed: u128, src: Source, checksum: u64, accepted: u64, bytes: usize) {
        if self.round > 0 {
            println!(
                "{},{},{:?},{:?},{},{},{},{},{},{},{}",
                self.case,
                self.round,
                self.method,
                self.mode,
                self.draws,
                self.repeats,
                elapsed,
                src.1,
                accepted,
                checksum,
                bytes
            );
        }
    }

    fn weighted(&self, w: &[u64], alt: &[u64]) {
        let m = self.method;
        let mut src = self.source();
        let mut table = Table::new(m, w);
        let bytes = table.bytes(w.len());
        let mut checksum = 0;
        let start = Instant::now();
        for j in 0..self.repeats {
            match self.mode {
                Build => {
                    black_box(Table::new(m, black_box(w)));
                }
                Total => {
                    let t = Table::new(m, black_box(w));
                    checksum += t.sample(&mut src, self.draws);
                }
                Hot => checksum += table.sample(&mut src, self.draws),
                Update => {
                    table.swap(m, black_box(if j % 2 == 0 { alt } else { w }), w.len() / 2);
                    if self.draws == 0 {
                        black_box(&table);
                    } else {
                        checksum += table.sample(&mut src, self.draws);
                    }
                }
            }
        }
        self.finish(start.elapsed().as_nanos(), src, checksum, 0, bytes);
    }

    fn recovery(&self, q: &[u64], p: &[u64]) {
        let m = self.method;
        let mut src = self.source();
        let table = Recovery::new(m, q, p);
        let bytes = 8 * (table.proposal.len() + table.surplus.len() + table.base.len());
        let (mut checksum, mut accepted) = (0, 0);
        let start = Instant::now();
        for _ in 0..self.repeats {
            let (s, a) = match self.mode {
                Build => {
                    black_box(Recovery::new(m, black_box(q), black_box(p)));
                    (0, 0)
                }
                Total => Recovery::new(m, black_box(q), black_box(p))
                    .sample(m, &mut src, self.draws, false),
                Hot => table.sample(m, &mut src, self.draws, false),
                Update => unreachable!(),
            };
            checksum += s;
            accepted += a;
        }
        self.finish(start.elapsed().as_nanos(), src, checksum, accepted, bytes);
    }
}

fn weighted(round: usize, rng: &mut SmallRng) {
    for n in [8, 64, 256, 1024, 4096] {
        for kind in ["compact", "factor", "wide", "skew"] {
            let case = format!("{kind}-{n}");
            let w: Vec<u64> = (0..n)
                .map(|i| {
                    let x = [1, 0, 3, 5, 2, 0, 1, 4][i % 8];
                    match kind {
                        "factor" => x << 20,
                        "wide" => 1_000_003 + (i * 7919 % 100003) as u64,
                        "skew" if i == n - 1 => 1 << 28,
                        _ => x,
                    }
                })
                .collect();
            let mut alt = w.clone();
            alt.swap(n / 2, n / 2 + 1);
            let mut methods = vec![Cdf, Alias, Index, RustAlias, Gsl];
            if total(&w).unwrap() / factor(&w) <= CAP {
                methods.push(Inverse);
            }
            if round == 0 {
                for &m in &methods {
                    let mut tab = Table::new(m, &w);
                    for weights in [&alt, &w] {
                        tab.swap(m, weights, n / 2);
                        if let Table::Kuno(_, _, data, _) = &tab {
                            if m == Alias {
                                audit(weights, data);
                            }
                            let Table::Kuno(_, _, expected, _) = Table::new(m, weights) else {
                                unreachable!()
                            };
                            assert_eq!(*data, expected);
                        }
                        let seed = SmallRng::seed_from_u64(1516);
                        let mut src = Source(seed.clone(), 0);
                        let mut other = Source(seed, 0);
                        let sum = tab.sample(&mut src, 1024);
                        assert_eq!(sum, Table::new(m, weights).sample(&mut other, 1024));
                        assert_eq!(src.1, other.1);
                    }
                }
            }
            for mode in [Build, Hot, Total, Update] {
                let counts: &[usize] = match mode {
                    Build => &[0],
                    Hot => &[4096],
                    Total => &[1, 4, 16, 64, 256, 1024, 4096, 8192, 16384],
                    Update => &[0, 1, 4, 16, 64, 256, 1024, 4096, 8192, 16384],
                };
                for &draws in counts {
                    let repeats = if mode == Hot {
                        16
                    } else if mode == Update && draws == 0 {
                        256
                    } else {
                        let min = if draws <= 64 { 128 } else { 8 };
                        (65536 / (n + draws * 2)).clamp(min, 2048)
                    };
                    methods.shuffle(rng);
                    for &method in &methods {
                        Trial {
                            case: &case,
                            round,
                            mode,
                            draws,
                            repeats,
                            method,
                        }
                        .weighted(&w, &alt);
                    }
                }
            }
        }
    }
}

fn recovery(round: usize, input: &[u64], rng: &mut SmallRng) {
    let n = 32000;
    assert_eq!(input.len(), 45 * n * 2);
    for (index, pair) in input.chunks_exact(2 * n).enumerate() {
        let case = format!("recovery-{index}");
        let (q, p) = pair.split_at(n);
        let t = total(q).unwrap();
        assert_eq!(Some(t), total(p));
        let extra: u64 = q.iter().zip(p).map(|(x, y)| y.saturating_sub(*x)).sum();
        let mut methods = vec![Delayed, Ranked];
        if t.checked_mul(extra.max(1)).is_some() {
            methods.push(Packed);
        }
        if round == 0 {
            for &m in &methods {
                let mut src = Source(SmallRng::seed_from_u64(1516), 0);
                Recovery::new(m, q, p).sample(m, &mut src, 4096, true);
            }
        }
        for mode in [Build, Hot, Total] {
            let counts: &[usize] = match mode {
                Build => &[0],
                Hot => &[4096],
                Total => &[1, 16, 256, 4096],
                _ => unreachable!(),
            };
            for &draws in counts {
                let repeats = if mode == Hot { 4 } else { 6 };
                methods.shuffle(rng);
                for &method in &methods {
                    Trial {
                        case: &case,
                        round,
                        mode,
                        draws,
                        repeats,
                        method,
                    }
                    .recovery(q, p);
                }
            }
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let rounds: usize = args[1].parse().unwrap();
    // Reject empty, all-zero, sum overflow, and joint ticket overflow.
    for bad in [&[][..], &[0, 0], &[u64::MAX, 1], &[1 << 63, 0]] {
        assert!(alias(bad).is_none());
    }
    for line in fs::read_to_string(&args[2]).unwrap().lines() {
        let words: Vec<u64> = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        let (w, expected) = words[1..].split_at(words[0] as usize);
        let (_, data) = alias(w).unwrap();
        assert_eq!(data, expected);
        audit(w, &data);
    }
    let bytes = fs::read(&args[3]).unwrap();
    let counts: Vec<u64> = bytes
        .chunks_exact(8)
        .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
        .collect();
    println!("case,round,method,mode,draws,repeats,ns,words,accepted,checksum,bytes");
    let mut rng = SmallRng::seed_from_u64(1516);
    for round in 0..=rounds {
        weighted(round, &mut rng);
        recovery(round, &counts, &mut rng);
    }
}

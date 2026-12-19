//! Native oracle for a prepared rand 0.9.2 WeightedIndex<u64>.
//! Each input line is "weight_count weights... tape...".
use rand::distr::{weighted::WeightedIndex, Distribution};
use rand::RngCore;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, panic_any, resume_unwind, AssertUnwindSafe};

struct EndOfTape;
struct Tape<'a>(&'a [u64], usize);

impl RngCore for Tape<'_> {
    fn next_u64(&mut self) -> u64 {
        let w = self.0.get(self.1).unwrap_or_else(|| panic_any(EndOfTape));
        self.1 += 1;
        *w
    }
    fn next_u32(&mut self) -> u32 {
        panic!("unexpected 32-bit read")
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        panic!("unexpected byte read")
    }
}

fn main() {
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if !info.payload().is::<EndOfTape>() {
            report(info)
        }
    }));
    for line in io::stdin().lock().lines() {
        let words: Vec<u64> = line.unwrap().split_whitespace()
            .map(|w| w.parse().unwrap()).collect();
        let (weights, tape) = words[1..].split_at(words[0] as usize);
        let dist = WeightedIndex::new(weights).unwrap();
        let mut rng = Tape(tape, 0);
        match catch_unwind(AssertUnwindSafe(|| dist.sample(&mut rng))) {
            Ok(index) => println!("{index} {}", rng.1),
            Err(p) if p.is::<EndOfTape>() => println!("EOF {}", rng.1),
            Err(p) => resume_unwind(p),
        }
    }
}

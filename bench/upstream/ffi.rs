//! Direct LP64 bindings to GSL's gsl_rng and NumPy's bitgen_t.
//! Only the random source is supplied by the harness. All samplers are linked.
use rand::RngCore;
use std::ffi::c_void;
use std::marker::PhantomData;

#[repr(C)]
struct GslType {
    name: *const u8,
    max: u64,
    min: u64,
    size: usize,
    set: Option<extern "C" fn(*mut c_void, u64)>,
    get: extern "C" fn(*mut c_void) -> u64,
    double: extern "C" fn(*mut c_void) -> f64,
}

#[repr(C)]
pub struct Gsl<'a> {
    kind: *const GslType,
    state: *mut c_void,
    borrowed: PhantomData<&'a mut ()>,
}

#[repr(C)]
pub struct BitGen<'a> {
    state: *mut c_void,
    u64: extern "C" fn(*mut c_void) -> u64,
    u32: extern "C" fn(*mut c_void) -> u32,
    double: extern "C" fn(*mut c_void) -> f64,
    raw: extern "C" fn(*mut c_void) -> u64,
    borrowed: PhantomData<&'a mut ()>,
}

// Each callback is installed for exactly the type of its borrowed generator.
extern "C" fn word<R: RngCore>(p: *mut c_void) -> u64 {
    unsafe { &mut *p.cast::<R>() }.next_u64()
}
extern "C" fn half<R: RngCore>(p: *mut c_void) -> u32 {
    unsafe { &mut *p.cast::<R>() }.next_u32()
}
extern "C" fn unit<R: RngCore>(p: *mut c_void) -> f64 {
    (word::<R>(p) >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
}

pub fn gsl<R: RngCore, T>(rng: &mut R, run: impl FnOnce(&Gsl) -> T) -> T {
    let kind = GslType {
        name: c"source".as_ptr().cast(),
        max: u64::MAX,
        min: 0,
        size: size_of::<R>(),
        set: None,
        get: word::<R>,
        double: unit::<R>,
    };
    run(&Gsl {
        kind: &kind,
        state: (rng as *mut R).cast(),
        borrowed: PhantomData,
    })
}

pub fn numpy<R: RngCore>(rng: &mut R) -> BitGen<'_> {
    BitGen {
        state: (rng as *mut R).cast(),
        u64: word::<R>,
        u32: half::<R>,
        double: unit::<R>,
        raw: word::<R>,
        borrowed: PhantomData,
    }
}

extern "C" {
    pub fn gsl_rng_uniform_int(r: &Gsl, n: u64) -> u64;
    fn gsl_ran_discrete_preproc(n: usize, p: *const f64) -> *mut c_void;
    fn gsl_ran_discrete(r: &Gsl, t: *const c_void) -> usize;
    fn gsl_ran_discrete_free(t: *mut c_void);
    pub fn gsl_ran_shuffle(r: &Gsl, out: *mut u64, n: usize, size: usize);
    pub fn gsl_ran_choose(
        r: &Gsl,
        out: *mut u64,
        k: usize,
        src: *const u64,
        n: usize,
        size: usize,
    ) -> i32;
    pub fn gsl_ran_hypergeometric(r: &Gsl, good: u32, bad: u32, k: u32) -> u32;
    pub fn random_bounded_uint64(
        r: &mut BitGen,
        off: u64,
        range: u64,
        mask: u64,
        masked: bool,
    ) -> u64;
    pub fn random_hypergeometric(r: &mut BitGen, good: i64, bad: i64, k: i64) -> i64;
}

pub struct Discrete(*mut c_void);
impl Discrete {
    pub fn new(weights: &[f64]) -> Self {
        let t = unsafe { gsl_ran_discrete_preproc(weights.len(), weights.as_ptr()) };
        assert!(!t.is_null());
        Self(t)
    }
    pub fn sample(&self, g: &Gsl) -> u64 {
        unsafe { gsl_ran_discrete(g, self.0) as u64 }
    }
}
impl Drop for Discrete {
    fn drop(&mut self) {
        unsafe { gsl_ran_discrete_free(self.0) }
    }
}

pub struct Tape<'a>(pub &'a [u64], pub usize);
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

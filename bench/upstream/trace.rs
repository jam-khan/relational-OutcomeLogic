//! Freestanding x86-64 adapters for replay under Unicorn.
#![no_std]
use core::{
    alloc::{GlobalAlloc, Layout},
    panic::PanicInfo,
    slice,
};
use rand::{
    seq::{index, IteratorRandom, SliceRandom},
    RngCore,
};

#[panic_handler]
fn abort(_: &PanicInfo) -> ! {
    unsafe { core::arch::asm!("ud2", options(noreturn)) }
}

// The emulator supplies a fresh, bounded arena for each call. There are no
// OS services in this image. The returned indices live until the next reset.
struct Arena;
#[global_allocator]
static ARENA: Arena = Arena;
unsafe impl GlobalAlloc for Arena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let next = 0x600000 as *mut usize;
        let addr = (*next + layout.align() - 1) & !(layout.align() - 1);
        if layout.size() > 0x610000 - addr {
            return core::ptr::null_mut();
        }
        *next = addr + layout.size();
        addr as *mut u8
    }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[repr(C)]
pub struct Tape {
    base: *const u64,
    len: usize,
    pos: usize,
}
impl RngCore for Tape {
    fn next_u64(&mut self) -> u64 {
        assert!(self.pos < self.len);
        self.pos += 1;
        unsafe { *self.base.add(self.pos - 1) }
    }
    fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        unreachable!()
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_shuffle(t: &mut Tape, a: *mut u64, n: usize) {
    slice::from_raw_parts_mut(a, n).shuffle(t);
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream(t: &mut Tape, a: *mut u64, n: usize, k: usize) -> usize {
    (0..n as u64).choose_multiple_fill(t, slice::from_raw_parts_mut(a, k))
}

#[no_mangle]
pub extern "C" fn rust_index(t: &mut Tape, n: usize, k: usize) -> *const u32 {
    let index::IndexVec::U32(ids) = index::sample(t, n, k) else {
        unreachable!()
    };
    assert_eq!(ids.len(), k);
    let p = ids.as_ptr();
    core::mem::forget(ids);
    p
}

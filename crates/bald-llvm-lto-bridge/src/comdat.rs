//! Hand LLVM the COMDAT policy as it rewrites rejected IR bodies.
use crate::Bytes;
use bald_llvm_lto_policy::comdat::Policy;
use std::ffi::c_void;
type Mutate = unsafe extern "C" fn(*mut c_void, Bytes);
pub(crate) type Rewrite = unsafe extern "C" fn(*mut c_void, usize, Bytes, Bytes, u32, *mut c_void, Mutate) -> u32;

pub(crate) unsafe extern "C" fn rewrite(
    context: *mut c_void,
    module: usize,
    group: Bytes,
    name: Bytes,
    local: u32,
    value: *mut c_void,
    mutate: Mutate,
) -> u32 {
    // SAFETY: LLVM retains the policy, strings and value through this callback.
    // The value is used only once: mutation can erase it and invalidate its name.
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let policy = unsafe { &*context.cast::<Policy>() };
        let replacement = unsafe { policy.replacement(module, group.slice(), name.slice(), local != 0) };
        if let Some(name) = replacement {
            unsafe { mutate(value, name.as_slice().into()) };
        }
    }));
    u32::from(result.is_err())
}

#[cfg(test)]
mod tests;

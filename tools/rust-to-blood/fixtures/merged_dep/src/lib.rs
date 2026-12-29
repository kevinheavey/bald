//! A dependency of `merged`. As a module it must mean what it means as a crate.
mod inner;

pub use inner::Shown;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
pub const TESTED: bool = cfg!(test);
pub const NOT_TESTED: bool = cfg!(not(test));

#[cfg(feature = "on")]
pub const FEATURES: u32 = 1;
#[cfg(not(feature = "on"))]
pub const FEATURES: u32 = 2;
#[cfg(feature = "off")]
pub const FEATURES: u32 = 3;

/// The same name as in `merged`.
pub fn name() -> u32 {
    crate::inner::hidden()
}

pub fn largest<T: Copy + PartialOrd>(xs: &[T], or: T) -> T {
    let mut best = or;
    for &x in xs {
        if x > best {
            best = x;
        }
    }
    best
}

#[macro_export]
macro_rules! doubled {
    ($x:expr) => {
        $x * 2
    };
}

pub fn four() -> u32 {
    doubled!(2)
}

/// Nothing in `merged` calls it, so nothing has to be said about it.
pub fn unused(f: impl Fn(u8) -> u8) -> std::io::Result<Vec<u8>> {
    f(1);
    std::fs::read("a")
}

#[test]
fn not_a_test_of_merged() {}

#[cfg(test)]
mod tests {
    #[test]
    fn neither() {}
}

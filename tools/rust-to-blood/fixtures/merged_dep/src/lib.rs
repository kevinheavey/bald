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

/// Cells that are filled once, by functions that not every crate calls.
pub mod cells {
    use std::sync::OnceLock;

    static VERSION: OnceLock<&'static str> = OnceLock::new();
    static NAME: OnceLock<String> = OnceLock::new();
    static CPUS: OnceLock<Option<Vec<usize>>> = OnceLock::new();
    static CALLED: OnceLock<u32> = OnceLock::new();
    static SHOWN: OnceLock<u32> = OnceLock::new();
    static ENDED: OnceLock<u32> = OnceLock::new();
    static LENT: OnceLock<u32> = OnceLock::new();
    static MADE: OnceLock<u32> = OnceLock::new();

    pub fn set_version(version: &'static str) {
        let _ = VERSION.set(version);
    }

    pub fn version(other: &'static str) -> &'static str {
        VERSION.get().copied().unwrap_or(other)
    }

    pub fn set_name(name: String) {
        let _ = NAME.set(name);
    }

    pub fn name_len() -> Option<usize> {
        NAME.get().map(|n| n.len())
    }

    pub fn set_cpus(cpus: Vec<usize>) {
        let _ = CPUS.set(Some(cpus));
    }

    pub fn cpus() -> Option<&'static [usize]> {
        CPUS.get()?.as_deref()
    }

    /// The crate calls this through another function.
    fn set_called(n: u32) {
        let _ = CALLED.set(n);
    }

    pub fn call(n: u32) {
        [n].iter().for_each(|&n| set_called(n));
    }

    pub fn called() -> Option<u32> {
        CALLED.get().copied()
    }

    /// The crate exports this.
    pub fn set_shown(n: u32) {
        let _ = SHOWN.set(n);
    }

    pub fn shown() -> Option<u32> {
        SHOWN.get().copied()
    }

    pub struct Ends(pub u32);

    impl Drop for Ends {
        fn drop(&mut self) {
            let _ = ENDED.set(self.0);
        }
    }

    pub fn ended() -> Option<u32> {
        ENDED.get().copied()
    }

    fn fill(cell: &OnceLock<u32>) -> u32 {
        *cell.get_or_init(|| 5)
    }

    pub fn lent() -> (u32, Option<u32>) {
        (fill(&LENT), LENT.get().copied())
    }

    pub fn made() -> (u32, Option<u32>) {
        (*MADE.get_or_init(|| 6), MADE.get().copied())
    }
}

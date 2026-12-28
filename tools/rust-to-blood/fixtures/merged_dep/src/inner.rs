pub(crate) fn hidden() -> u32 {
    7
}

#[derive(Debug, PartialEq)]
pub struct Shown(pub(in crate::inner) u32);

impl Shown {
    pub fn new(x: u32) -> crate::Shown {
        Shown(x)
    }
}

#[macro_export]
macro_rules! twice_named {
    ($x:expr) => {
        $crate::name() * 2 + $x
    };
}

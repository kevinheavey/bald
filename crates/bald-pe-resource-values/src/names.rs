#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub enum Name {
    String(Vec<u16>),
    Id(u32),
}

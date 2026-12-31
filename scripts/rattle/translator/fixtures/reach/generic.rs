pub enum Pair<L, R> {
    Left(L),
    Right(R),
}
impl<L: AsRef<str>, R: AsRef<str>> AsRef<str> for Pair<L, R> {
    fn as_ref(&self) -> &str {
        match self {
            Self::Left(l) => l.as_ref(),
            Self::Right(r) => r.as_ref(),
        }
    }
}

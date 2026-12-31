pub enum Pair<L, R> {
    Left(L),
    Right(R),
}
impl<L: AsMut<str>, R: AsMut<str>> AsMut<str> for Pair<L, R> {
    fn as_mut(&mut self) -> &mut str {
        match self {
            Self::Left(l) => l.as_mut(),
            Self::Right(r) => r.as_mut(),
        }
    }
}

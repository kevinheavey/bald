use core::any::TypeId as Tag;

pub fn identify<A: 'static>() -> Tag {
    Tag::of::<A>()
}

pub fn callback<B: 'static, Unrelated>(_: Unrelated) -> Tag {
    let call: fn() -> Tag = identify::<B>;
    call()
}

pub trait Kind {
    fn kind<C: 'static>(&self) -> Tag;
}

pub struct Reader;
impl Kind for Reader {
    fn kind<D>(&self) -> Tag
    where
        D: 'static,
    {
        callback::<D, _>(0u8)
    }
}

pub fn via_trait<R: Kind, E: 'static>(reader: &R) -> Tag {
    reader.kind::<E>()
}

#[test]
fn identity_not_size() {
    let reader = Reader;
    let first = via_trait::<Reader, u8>(&reader);
    let second = via_trait::<Reader, i8>(&reader);
    assert!(first != second);
    assert!(first == Tag::of::<u8>());
    assert!(second == Tag::of::<i8>());
    assert!(callback::<u8, _>(&reader) == first);
    assert!(identify::<usize>() == via_trait::<Reader, usize>(&reader));
}

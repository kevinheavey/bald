use super::*;

const LIB: &str = r#"
#[repr(C)]
#[derive(Clone,Copy)]
pub struct Pair { pub lo:u32, pub hi:u32 }
#[cfg(target_pointer_width="32")]
#[repr(C)]
#[derive(Copy,Clone)]
pub union Word { pub n:u32, pub ptr:*const u8 }
#[cfg(target_pointer_width="64")]
#[repr(C)]
#[derive(Copy,Clone)]
pub union Word {
    pub n:u64,
    pub pair:Pair,
    pub bytes:[u8;8],
    pub short:u16,
    pub ptr:*const u8,
}
#[repr(C,packed)]
#[derive(Copy,Clone)]
pub struct Message { pub tag:u8, pub data:Word, pub code:u16 }
#[repr(C)]
#[derive(Copy,Clone)]
pub struct Payload { pub tag:u8, pub word:Word }
#[repr(C)]
#[derive(Copy,Clone)]
pub union Event { pub payload:Payload, pub empty:u64 }
pub const fn message(n:u64)->Message {
    Message{tag:5, data:Word{n}, code:7}
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test] fn fields() {
        let value = Word { short: 0xdef0 };
        let small = unsafe { value.short };
        assert_eq!(small, 0xdef0);
        let byte=4u8;
        let mut m=message(9);
        m.data=Word{ptr:&byte};
        let ptr=unsafe{m.data.ptr};
        assert_eq!(ptr, &byte as *const u8);
        assert_eq!(unsafe{*ptr},4);
    }
}
"#;
const SAMPLE: Sample = Sample {
    header: LIB,
    user: r#"
pub use header::Word as Alias;
use header::{Pair, Message, Event};
pub unsafe fn extract(x: &Message)->Pair {
    unsafe { x.data.pair }
}
pub unsafe fn low(x: &Message)->u32 {
    unsafe { x.data.pair.lo }
}
pub unsafe fn high(x: &Event)->u32 {
    unsafe { x.payload.word.pair.hi }
}
pub unsafe fn save(x: &Event, out: &mut Message) {
    unsafe { out.code = x.payload.word.short; }
}
pub fn replace(x:&mut Message, pair:Pair) {
    x.data = Alias { pair };
}
pub struct Other{pub n:u64}
pub fn plain(x:Other)->u64{x.n}
"#,
    client: r#"
fn main(){
    use header::{Pair,Message};
    assert_eq!(core::mem::size_of::<user::Alias>(),8);
    assert_eq!(core::mem::align_of::<user::Alias>(),8);
    assert_eq!(core::mem::size_of::<Message>(),11);
    assert_eq!(core::mem::align_of::<Message>(),1);
    let mut x=header::message(0x1234567887654321);
    let p=unsafe{user::extract(&x)};
    assert_eq!(p.lo,0x87654321);
    assert_eq!(p.hi,0x12345678);
    assert_eq!(unsafe{user::low(&x)},p.lo);
    let event=header::Event{payload:header::Payload{tag:12,word:x.data}};
    assert_eq!(unsafe{user::high(&event)},p.hi);
    unsafe{user::save(&event,&mut x)};
    let code=x.code;
    assert_eq!(code,0x4321);
    x.code=7;
    user::replace(&mut x, Pair { lo:5, hi:3 });
    let n=unsafe{x.data.n};
    assert_eq!(n,(3u64<<32)+5);
    let bytes=unsafe{x.data.bytes};
    assert_eq!(bytes,[5,0,0,0,3,0,0,0]);
    let data=user::Alias{short:17};
    let y=Message{data,..x};
    let s=unsafe{y.data.short};
    assert_eq!(s,17);
    assert_eq!({y.code},7);
    assert_eq!(user::plain(user::Other{n:23}),23);
    println!("{n} {s}");
}
"#,
    expected: b"12884901893 17\n",
    checks: &[
        "pub struct Word",
        "pub struct __BaldWirePayload_Word",
        "fn __bald_union_make_n",
        "pub const fn __bald_union_ptr_ptr",
        "pub const fn __bald_union_ptr_payload",
        "offset_of!(Message, code) == 9",
    ],
};

#[test]
fn public_fields_use_preserved_storage() -> Result<()> {
    checked(tempfile::tempdir()?.path(), false, &SAMPLE)
}

#[test]
fn rejects_ambiguous_or_unsupported_member_access() -> Result<()> {
    let cases = [
        ("pub fn pointer(w:&Word)->*const u64{unsafe{&raw const w.n}}", "packed projection"),
        ("pub unsafe fn small(w:*const Word)->u16{unsafe{(*w).short}}", "packed projection"),
        ("pub fn change(w:&mut Word){w.n=1;}", "packed projection"),
        ("pub fn borrow_part(w:&Word)->&u32{unsafe{&w.pair.lo}}", "packed projection"),
        ("pub fn skip_part(w:&Word){unsafe{let _=w.pair.lo;}}", "packed projection"),
        ("pub fn mutate_part(w:&mut Word){unsafe{w.pair.lo=0;}}", "packed projection"),
        ("pub fn index(w:&Word)->u8{unsafe{w.bytes[0]}}", "packed projection"),
        ("pub fn take_ptr(e:&Event)->*const u8{unsafe{e.payload.word.ptr}}", "packed projection"),
        ("pub fn ignored(w:&Word){unsafe{let _=w.pair;}}", "packed projection"),
        ("pub fn borrow(w:&Word)->&u64{unsafe{&w.n}}", "packed projection"),
        ("pub fn destruct(w:Word)->u64{unsafe{let Word{n}=w;n}}", "packed pattern"),
        (r#"pub extern "C" fn by_value(w:Word){}"#, "foreign ABI"),
        (r#"pub fn apply(f:unsafe extern "C" fn(Word),w:Word) {unsafe{f(w)}}"#, "foreign ABI"),
        (r#"#[repr(C)] pub struct Wrapper{pub w:Word} unsafe extern "C" {pub fn ret()->Wrapper;}"#, "foreign ABI"),
        (r#"#[repr(C)] union Outer{w:Word,n:u64} unsafe extern "C" {fn transfer(w:Outer);}"#, "foreign ABI"),
        (
            r#"#[cfg(test)]type Inner=i64; #[cfg(not(test))]type Inner=u64;
        #[repr(C)]#[derive(Copy,Clone)]pub union Diff{pub a:Inner}"#,
            "layouts differ",
        ),
        ("#[repr(C)]#[derive(Copy,Clone)]pub union Maybe<T:Copy>{pub t:T,pub u:u64}", "unsupported packed layout"),
        ("#[repr(C)]#[derive(Copy,Clone)]pub union Hidden{pub t:u8,u:u64}", "unsupported packed layout"),
        ("#[repr(C)]#[derive(Copy,Clone)]pub union Flags{pub flag:bool,pub n:u8}", "unsupported packed layout"),
        ("pub fn __bald_union_make_n(){}", "helper name collision"),
    ];
    for (body, reason) in cases {
        let d = tempfile::tempdir()?;
        let p = source(d.path(), "header", &format!("{LIB}\n{body}"))?;
        let graph = Graph::from([("header".into(), p)]);
        let r = Resolver::new(&graph)?;
        let err = emit::generate(d.path(), "header", &graph["header"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "expected {reason} for {body}, got {err:#}");
        ensure!(!d.path().join("bald_translated").exists());
    }
    Ok(())
}

use super::*;
use crate::graph::Graph;

#[test]
fn byte_reborrows_and_extern_comparisons_need_type_evidence() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let path = src.join("lib.rs");
    let code = r#"
use core::mem::MaybeUninit;
struct Hooks { free: unsafe extern "C" fn(u32) }
unsafe extern "C" fn a(_:u32) {}
unsafe extern "C" fn b(_:u32) { std::process::abort() }
static INITIAL: Hooks=Hooks{free:a};
impl Hooks { fn first(&self)->bool { self.free == INITIAL.free } }
unsafe fn borrow(x:&[u8])->&[MaybeUninit<u8>] {
    unsafe { &*(x as *const [u8] as *const [MaybeUninit<u8>]) }
}
unsafe fn output(x:&mut [u8])->&mut [MaybeUninit<u8>] {
    unsafe { &mut *(x as *mut _ as *mut [MaybeUninit<u8>]) }
}
fn main(){
    assert!(INITIAL.first());
    assert!(!Hooks{free:b}.first());
    let mut bytes=[5u8;34];
    assert!(unsafe{borrow(&bytes[9..]).as_ptr().cast::<u8>()}==bytes[9..].as_ptr());
    let original=bytes.as_ptr();
    let buf=unsafe{output(&mut bytes)};
    assert!(buf.as_ptr().cast::<u8>()==original);
    assert!(buf.len()==34);
    buf[31].write(2);
    assert!(bytes[31]==2);
}
"#;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: src.clone(), edition: "2021".into(), ..Default::default() };
    fs::write(&path, code)?;
    let rows = r.codec("example", &p, &src, false)?;
    assert_eq!(rows.matches("codec_bytes\t").count(), 2);
    assert_eq!(rows.matches("codec_equal\t").count(), 1);
    let mut edits = Edits::new();
    pointers(&src, &rows, &mut edits)?;
    write(&src, edits)?;
    let changed = fs::read_to_string(&path)?;
    let exe = temp.path().join("test");
    for text in [code, &changed] {
        fs::write(&path, text)?;
        ensure!(
            Command::new("rustc")
                .args(["-O", "--edition=2021", "--cap-lints=allow"])
                .arg(&path)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success(),
            "compile output views"
        );
        ensure!(Command::new(&exe).status()?.success(), "output views or pointer identity changed");
    }
    fs::write(&path, code.replace("extern \"C\" ", "").replace("u8", "u16"))?;
    let unrelated = r.codec("example", &p, &src, false)?;
    assert!(!unrelated.contains("codec_bytes") && !unrelated.contains("codec_equal"));
    Ok(())
}

#[test]
fn private_arrays_require_exact_widths_and_unchanged_object_bytes() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let path = src.join("lib.rs");
    let code = r#"
struct State<const N:usize>{ bytes:[u8;N] }
impl<const N:usize> State<N>{const NEW:Self=Self{bytes:[42;N]};}
pub fn init()->[u8;16]{let s:State<16>=State::NEW;s.bytes}

struct Tables<const N:usize>;
const fn matrix<const K:usize>()->[[u32;256];8]{[[K as u32;256];8]}
impl<const N:usize> Tables<N> { const WORDS:[[u32;256];8]=matrix::<N>(); }
fn inner<const N:usize>(index:usize)->u32 {Tables::<N>::WORDS[0][index]}
fn outer<const N:usize>(a:u32, b:&[u8])->u32 { a^inner::<N>(b[0] as usize) }
pub fn drive(x:&[u8])->u32 {outer::<3>(1,x)}
#[test] fn more(){assert_eq!(outer::<6>(1,&[4]),7);}
"#;
    fs::write(&path, code)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: src.clone(), edition: "2021".into(), ..Default::default() };
    let rows = r.codec("example", &p, &src, false)?;
    let test = r.codec("example", &p, &src, true)?;
    let mut edits = Edits::new();
    let constants = arrays::prepare(&src, "example", &p, [&rows, &test], &mut edits)?;
    assert_eq!(constants.report["initializer_widths"], json!([16]));
    let open = rows.replace("\t3\n", "\t?\n");
    assert!(arrays::prepare(&src, "example", &p, [&open, &test], &mut Edits::new()).is_err());
    write(&src, edits)?;
    arrays::recheck(&src, "example", &p, &constants)?;
    r.codec("example", &p, &src, true)?;
    let staged = fs::read_to_string(&path)?;
    assert!(staged.contains("Tables<3>") && staged.contains("Tables<6>"));
    fs::write(&path, staged.replacen("[[3, 3,", "[[0, 3,", 1))?;
    let err = arrays::recheck(&src, "example", &p, &constants).unwrap_err().to_string();
    assert!(err.contains("array changed"), "{err}");
    Ok(())
}

#[test]
fn preserve_the_allocator_symbol_signature_and_cfg() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let path = src.join("lib.rs");
    let code = r#"
#[cfg(unix)]
unsafe extern "C" fn release(p: *mut u8) {
    extern "C" {
        fn free(data: *mut u8);
    }
    free(p);
}
"#;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: src.to_owned(), edition: "2021".into(), ..Default::default() };
    fs::write(&path, code)?;
    let before = r.codec("example", &p, src, false)?;
    let mut edits = Edits::new();
    declarations(&path, &mut edits)?;
    write(src, edits)?;
    let changed = fs::read_to_string(&path)?;
    assert_eq!(changed.matches("#[cfg(unix)]").count(), 2);
    assert_eq!(changed.matches("unsafe extern \"C\" {").count(), 1);
    let after = r.codec("example", &p, src, false)?;
    assert_eq!(foreign(&before).len(), 1);
    assert_eq!(foreign(&before), foreign(&after));
    for other in [
        code.replace("fn free", "#[link_name = \"other\"] fn free"),
        code.replace("extern \"C\" {", "extern \"C-unwind\" {"),
        code.replace("fn free", "fn second(); fn free"),
    ] {
        fs::write(&path, other)?;
        assert!(declarations(&path, &mut Edits::new()).is_err());
    }
    Ok(())
}

#[test]
fn packed_dot_needs_typed_constants_and_one_adjacent_consumer() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let path = src.join("lib.rs");
    let code = r#"
use core::arch::x86_64::{__m256i,_mm256_sad_epu8,_mm256_maddubs_epi16,_mm256_madd_epi16};
const fn load(v:[u8;32]) -> __m256i { unsafe { core::mem::transmute(v) } }
const WEIGHTS:__m256i = load([32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,
    16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]);
const UNITS:__m256i = unsafe { core::mem::transmute([1i16;16]) };
const BLANK:__m256i = load([0;32]);
#[target_feature(enable="avx2")]
pub unsafe fn stripes(v:__m256i) -> (__m256i,__m256i) {
    let plain = _mm256_sad_epu8(v, BLANK);
    let pairs = _mm256_maddubs_epi16(v, WEIGHTS);
    let group = _mm256_madd_epi16(pairs, UNITS);
    (plain,group)
}
"#;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: src.to_owned(), edition: "2021".into(), ..Default::default() };
    let stage = |input: &str| -> Result<String> {
        fs::write(&path, input)?;
        let rows = r.codec("example", &p, src, false)?;
        let tests = r.codec("example", &p, src, true)?;
        let mut edits = Edits::new();
        dots::specialize(src, &path, &syn::parse_file(input)?, [&rows, &tests], &mut edits)?;
        write(src, edits)?;
        Ok(fs::read_to_string(&path)?)
    };
    let valid = stage(code)?;
    assert!(valid.contains("self::__codec_sum8(v)"), "{valid}");
    assert!(valid.contains("let group = self::__codec_taps(v, self::__codec_words([32, 31, 30"));
    assert!(!valid.contains("let pairs ="));
    let other = stage(&code.replace("[0;32]", "[1;32]"))?;
    assert!(other.contains("_mm256_sad_epu8(v, BLANK)") && other.contains("self::__codec_taps(v,"));
    for wrong in [
        code.replace("32,31,30", "31,32,30"),
        code.replace("[1i16;16]", "[2i16;16]"),
        code.replace("16(pairs, UNITS)", "16(v, UNITS)"),
        code.replace("    let group", "    let _ = v;\n    let group"),
        code.replace("(plain,group)", "(pairs,group)"),
        code.replace("(plain,group)", "let _ = || pairs; (plain,group)"),
        code.replace("(plain,group)", "#[cfg(test)] let _ = pairs; (plain,group)"),
        code.replace("let pairs =", "let pairs:__m256i ="),
        code.replace("v, WEIGHTS", "v, load([42;32])"),
    ] {
        let staged = stage(&wrong)?;
        assert!(!staged.contains("self::__codec_taps("), "{staged}");
        assert!(staged.contains("self::__codec_sum8(v)") && staged.contains("_mm256_maddubs_epi16(v,"));
    }
    Ok(())
}

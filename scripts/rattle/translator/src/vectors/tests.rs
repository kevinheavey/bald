use super::*;
use crate::{emit, graph::Graph};

const FIRST: &str = r#"
use core::arch::x86_64;
pub trait Element: Copy {}
impl Element for x86_64::__m128i {}
impl Element for x86_64::__m512 {}
pub fn dimensions<T:Element>() -> (usize,usize) {
    (std::mem::size_of::<T>(),std::mem::align_of::<T>())
}
pub fn pass(s:x86_64::__m128i)->x86_64::__m128i{s}
"#;
const SECOND: &str = r#"
use std::arch::x86_64::{__m128i as Word, __m512};
pub fn use_pass(s:Word)-> Word { registry::pass(s) }
pub fn observe()->usize {
    assert_eq!(registry::dimensions::<Word>(),(16,16));
    assert_eq!(registry::dimensions::<__m512>(),(64,64));
    registry::dimensions::<Word>().1 + registry::dimensions::<__m512>().1
}
"#;

#[test]
fn preserve_distinct_types_and_reject_unavailable_operations() -> Result<()> {
    example(false)
}

#[test]
fn private_architecture_glob_and_computed_controls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let graph =
        Graph::from([("ops".into(), Package { src: src.clone(), edition: "2021".into(), ..Default::default() })]);
    let resolver = Resolver::new(&graph)?;
    let input = r#"
mod inner {
    pub use core::arch::x86_64::*;
    pub const fn order(a:i32,b:i32)->i32{ (a << 3) | b }
}
use crate::inner::{order,__m128i,_mm_shuffle_epi32,_mm_sub_epi16,_mm_cvtsi128_si64,
    _mm_mullo_epi16,_mm_mulhi_epu16,_mm_slli_epi16,_mm_slli_epi32};
const DISTANCE:i32 = 1 << 3;
pub unsafe fn pick(x:__m128i,y:__m128i)->i64 {
    unsafe {
        let hi=_mm_mulhi_epu16(x,y);
        let lo=_mm_mullo_epi16(x,y);
        let diff=_mm_sub_epi16(_mm_slli_epi16(hi,DISTANCE),_mm_slli_epi32(lo,16));
        _mm_cvtsi128_si64(_mm_shuffle_epi32(diff,order(3,3)))
    }
}
"#;
    let generate = |s: &str| {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(tmp.path(), "ops", &graph["ops"], &BTreeMap::new(), &resolver)
    };
    let (label, changes) = generate(input)?;
    let body = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(body.contains("use crate::inner::{order,"));
    assert!(body.contains("pub const fn order(a:i32,b:i32)->i32{ (a << 3) | b }"));
    assert!(body.contains("_mm_shuffle_epi32::<{order(3,3)}>(diff)"));
    assert!(body.contains("_mm_slli_epi16::<{DISTANCE}>(hi)"));
    let change = changes.iter().find(|v| v["rule"] == "nominal vector types").context("missing vector change")?;
    let imports = change["imports"].as_array().unwrap();
    assert_eq!(imports.iter().filter(|r| r["via_local_module"] == true).count(), 1);
    assert_eq!(imports.iter().filter(|r| r["private_module_glob"] == true).count(), 1);
    for mode in ["library", "test"] {
        assert_eq!(change["operations"]["controls"][mode]["_mm_shuffle_epi32"], json!([27]));
        assert_eq!(change["operations"]["controls"][mode]["_mm_slli_epi16"], json!([8]));
    }
    for bad in [
        input.replace("mod inner", "pub mod inner"),
        format!("{input}\npub use inner::*;"),
        format!("{input}\npub mod visible {{pub use crate::inner::*;}}"),
        format!("{input}\n#[cfg(test)] pub use inner::*;"),
    ] {
        let err = generate(&bad).unwrap_err();
        ensure!(format!("{err:#}").contains("public architecture exports"), "{err:#}");
    }
    let err = generate(&input.replace("order(3,3)", "order(39,3)")).unwrap_err();
    ensure!(format!("{err:#}").contains("explicit const argument"), "{err:#}");
    Ok(())
}

#[test]
fn never_lower_a_cache_hint_to_a_no_op_or_foreign_call() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    let p = Package { src, edition: "2024".into(), target_env: Some("gnu".into()), ..Default::default() };
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    for call in ["hint(p,locality)", "hint::<{locality}>(p)"] {
        let code = format!(
            "use core::arch::x86_64::{{_mm_prefetch as hint,_MM_HINT_T0 as locality}}; #[inline(always)] pub fn warm(p:*const i8){{unsafe{{{call}}}}}"
        );
        fs::write(p.src.join("lib.rs"), &code)?;
        let why = emit::generate(root, "user", &p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{why:#}").contains("no inline cache hint"), "{why:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}

#[test]
fn resolve_functions_and_test_only_references() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let input = r#"
use std::arch::x86_64::{__m128i as Word, _mm_set1_epi8 as broadcast, _mm_movemask_epi8};
pub fn mask(b:i8) -> i32 {
    let word: Word = unsafe {broadcast(b)};
    unsafe {_mm_movemask_epi8(word)}
}
mod wide {
    use core::arch::x86_64::*;
    pub unsafe fn read(p:*const u8) -> i32 {
        unsafe { _mm256_movemask_epi8(_mm256_loadu_si256(p.cast())) }
    }
    #[cfg(test)]
    fn extra() { let _ = unsafe {_mm256_setzero_si256()}; }
}
"#;
    let graph =
        Graph::from([("ops".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let resolver = Resolver::new(&graph)?;
    let generate = |source: &str| -> Result<_> {
        fs::write(src.join("lib.rs"), source)?;
        emit::generate(tmp.path(), "ops", &graph["ops"], &BTreeMap::new(), &resolver)
    };
    let (label, changes) = generate(input)?;
    let edit = changes.iter().find(|v| v["rule"] == "nominal vector types").context("missing vector evidence")?;
    let ops = &edit["operations"];
    assert_eq!(edit["codegen"]["review_wide_masks"], true);
    assert!(edit["limit"].as_str().unwrap().contains("_mm256_movemask_epi8"));
    let mut expected = json!({"_mm_set1_epi8":1,"_mm_movemask_epi8":1,"_mm256_movemask_epi8":1,"_mm256_loadu_si256":1});
    assert_eq!(ops["library"], expected);
    expected["_mm256_setzero_si256"] = json!(1);
    assert_eq!(ops["test"], expected);
    assert_eq!(ops["available"].as_object().unwrap().len(), 57);
    assert_eq!(ops["imm8"].as_array().unwrap().len(), 14);
    assert_eq!(ops["control_maximum"]["_mm_extract_epi8"], 15);
    assert_eq!(ops["control_maximum"]["_mm256_extract_epi8"], 31);
    assert_eq!(ops["control_maximum"]["_mm256_extract_epi64"], 3);
    let path = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
    let translated = fs::read_to_string(path)?;
    assert_eq!(input.len(), translated.len());
    assert_eq!(translated.matches(NAME).count(), 2);
    let err = generate(&input.replace("_mm256_setzero_si256", "_mm256_setzero_pd")).unwrap_err();
    ensure!(format!("{err:#}").contains("unsupported x86_64 operation _mm256_setzero_pd"), "{err:#}");
    Ok(())
}

#[test]
fn inline_test_module_has_its_own_imports_and_detection_sites() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let graph =
        Graph::from([("ops".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&graph)?;
    let input = r#"
use core::arch::x86_64;
#[target_feature(enable = "avx2")]
pub unsafe fn zero() -> x86_64::__m256i { x86_64::_mm256_setzero_si256() }
#[cfg(all(test, target_arch="x86_64"))]
mod extra {
    use core::arch::x86_64::*;
    pub fn active()->bool { std::is_x86_feature_detected!("ssse3") }
    #[target_feature(enable = "ssse3")]
    pub unsafe fn other() -> __m128i { _mm_setzero_si128() }
}
"#;
    fs::write(src.join("lib.rs"), input)?;
    let (label, edits) = emit::generate(tmp.path(), "ops", &graph["ops"], &BTreeMap::new(), &r)?;
    for (rule, count) in [("x86-64 target features", 2), ("nominal vector types", 1)] {
        let edit = edits.iter().find(|e| e["rule"] == rule).unwrap();
        let record = &edit["configuration_specific_files"][0];
        assert_eq!(record["only"], "test");
        assert_eq!(record["evidence"], "inline module cfg");
        assert_eq!(record["sites"], count);
    }
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(code.len(), input.len());
    assert_eq!(code.matches("rt_simd").count(), 2);
    assert!(code.contains(r#"::rt_cpu::detected!("ssse3")"#));
    assert!(!code.contains("#[target_feature"));
    Ok(())
}

#[test]
fn only_closed_trait_shifts_may_forward_an_immediate() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let g = Graph::from([("words".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&g)?;
    let source = r#"
use core::arch::x86_64::{__m256i as V,_mm256_srli_epi16 as move_bits};
pub(crate) trait Step:Sized { unsafe fn step<const N:i32>(self)->Self; }
impl Step for V {
    unsafe fn step<const COUNT:i32>(self)->Self { unsafe { move_bits(self, COUNT) } }
}
pub unsafe fn four(x:V)->V { unsafe { x.step::<4>() } }
#[cfg(test)]
mod checks {
    use super::*;
    pub unsafe fn two(x:V)->V { unsafe { <V as Step>::step::<2>(x) } }
}
"#;
    let emit = |input: &str| {
        fs::write(src.join("lib.rs"), input)?;
        emit::generate(tmp.path(), "words", &g["words"], &BTreeMap::new(), &r)
    };
    let (label, changes) = emit(source)?;
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("move_bits::<COUNT>(self)"));
    let report = changes.iter().find(|e| e["rule"] == "nominal vector types").unwrap();
    let facts = &report["operations"]["parameters"];
    assert_eq!(facts["library"][0]["values"], json!([4]));
    assert_eq!(facts["test"][0]["values"], json!([2, 4]));
    assert_eq!(facts["test"][0]["parameter"], "COUNT");
    for bad in [
        source.replace("pub(crate) trait", "pub trait"),
        source.replace("fn four(x:V)", "fn four<const M:i32>(x:V)").replace("step::<4>", "step::<M>"),
        source.replace("::<2>", "::<256>"),
        format!("{source} pub fn take() -> unsafe fn(V)->V {{ <V as Step>::step::<300> }}"),
    ] {
        let error = emit(&bad).unwrap_err();
        ensure!(format!("{error:#}").contains("explicit const argument"), "{error:#}");
    }
    Ok(())
}

#[test]
fn narrow_extraction_bounds_and_location_changes_are_checked() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let g =
        Graph::from([("indices".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&g)?;
    let input = r#"use core::arch::x86_64::*;
pub unsafe fn take(a:__m128i,b:__m256i)->(i32,i32,i64){
    unsafe { (_mm_extract_epi8(a, 15),_mm256_extract_epi8::<31>(b),_mm256_extract_epi64(b, 3)) }
}"#;
    let emit = |s: &str| {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(tmp.path(), "indices", &g["indices"], &BTreeMap::new(), &r)
    };
    let (_, edits) = emit(input)?;
    let report = edits.iter().find(|e| e["rule"] == "nominal vector types").unwrap();
    assert_eq!(report["legacy_controls"]["renumbered_literals"], json!({"library":2,"test":2}));
    for bad in [input.replace("a, 15", "a, 16"), input.replace("::<31>", "::<32>"), input.replace("b, 3", "b, 4")] {
        let error = emit(&bad).unwrap_err();
        ensure!(format!("{error:#}").contains("invalid _mm"), "{error:#}");
    }
    let sensitive = input.replace("b, 3)) }", "b, 3)) } } pub fn position()->u32 { column!()");
    let error = emit(&sensitive).unwrap_err();
    let message = format!("{error:#}");
    ensure!(["column", "location", "changed Rust MIR"].iter().any(|s| message.contains(s)), "{message}");
    Ok(())
}

#[test]
fn check_immediates_before_codegen() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let graph =
        Graph::from([("ops".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let resolver = Resolver::new(&graph)?;
    let translate = |test: &str| {
        let input = format!(
            "use core::arch::x86_64::{{__m128i as V, _mm_srli_epi64 as shift, _mm_shuffle_epi32 as reorder}};
             pub unsafe fn apply(v:V) -> V {{
                 unsafe {{ shift::<0>(reorder::<0b01_00_11_10>(v)) }}
             }}
             #[cfg(test)]
             mod checked {{
             use super::*;
             pub unsafe fn other<const I:i32>(v:V) -> V {{
                 unsafe {{ {test} }}
             }}
             }}"
        );
        fs::write(src.join("lib.rs"), input)?;
        emit::generate(tmp.path(), "ops", &graph["ops"], &BTreeMap::new(), &resolver)
    };
    let (_, changes) = translate("shift::<255>(v)")?;
    let edit = changes.iter().find(|v| v["rule"] == "nominal vector types").context("missing vector evidence")?;
    let controls = &edit["operations"]["controls"];
    assert_eq!(controls["library"], json!({"_mm_srli_epi64":[0],"_mm_shuffle_epi32":[78]}));
    assert_eq!(controls["test"], json!({"_mm_srli_epi64":[0,255],"_mm_shuffle_epi32":[78]}));
    let (label, converted) = translate("shift(reorder(v, 0b01_00_11_10), 32)")?;
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("shift::<32>(reorder::<0b01_00_11_10>(v))"));
    let edit = converted.iter().find(|v| v["rule"] == "nominal vector types").unwrap();
    assert_eq!(edit["fixed_width"], false);
    assert_eq!(edit["legacy_controls"]["sites"].as_array().unwrap().len(), 2);
    for input in ["shift::<256>(v)", "reorder::<{-1}>(v)", "reorder::<I>(v)", "shift(v, 256)", "shift(v, I)"] {
        let err = translate(input).unwrap_err();
        ensure!(format!("{err:#}").contains("explicit const argument"), "{input}: {err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn traits_across_library_boundaries() -> Result<()> {
    example(true)
}

fn example(staged: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let mut graph = Graph::new();
    for (n, s) in [("registry", FIRST), ("consumer", SECOND)] {
        let src = dir.join(n).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), s)?;
        let mut package = Package { src, edition: "2024".to_owned(), ..Package::default() };
        if n == "consumer" {
            package.deps.insert("registry".into());
        }
        graph.insert(n.into(), package);
    }
    let root = if staged { crate::staging::workspace()?.0 } else { dir.into() };
    let resolver = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    let mut deps = BTreeSet::new();
    for name in ["registry", "consumer"] {
        let (label, changes) = emit::generate(&root, name, &graph[name], &labels, &resolver)?;
        let path = root.join(label.trim_start_matches("//"));
        let dependency = dependency(&root, &path)?.context("missing vector library")?;
        let rule = changes.iter().find(|v| v["rule"] == "nominal vector types").context("missing vector evidence")?;
        assert_eq!(rule["library"], dependency);
        assert_eq!(rule["codegen"]["review_wide_masks"], false);
        assert_eq!(rule["vectors"]["__m128i"], json!({"lane":"i64","count":2,"size":16,"align":16}));
        assert_eq!(rule["vectors"]["__m512bh"]["lane"], "u16");
        assert!(rule["vectors"].get("__m128h").is_none());
        deps.insert(dependency);
        labels.insert(name.into(), label);
    }
    assert_eq!(deps.len(), 1);
    let forms = emit::forms::inventory(&root, &labels)?;
    assert_eq!(forms["root_counts"], json!({"rust_rs":2}));
    assert_eq!(forms["support_root_counts"], json!({"native_rt":1}));
    assert_eq!(forms["support_module_counts"], json!({"native_rt":1}));
    assert_eq!(forms["native_rt"]["packages"], json!([]));
    assert_eq!(forms["native_rt"]["support"], json!(deps));
    assert_eq!(forms["native_rt"]["direct_support_users"], json!(["consumer", "registry"]));
    if staged {
        let units = ["registry", "consumer"].map(|n| (n.to_owned(), &graph[n], labels[n].as_str()));
        let driver = dir.join("driver.rs");
        fs::write(&driver, r#"fn main(){let n=consumer::observe();assert_eq!(n,80);println!("{}",n);}"#)?;
        return crate::compare::run_units(&root, &units, &driver, Default::default(), dir, &resolver);
    }
    let dep_dir = root.join(deps.first().unwrap().trim_start_matches("//"));
    fs::write(dep_dir.join("src/access.rt"), "changed")?;
    assert!(dependency(&root, &root.join(labels["consumer"].trim_start_matches("//"))).is_err());
    let p = &graph["registry"];
    for (input, reason) in [
        (
            "use core::arch::x86_64; pub fn op()->x86_64::__m128 {unsafe{x86_64::_mm_setzero_ps()}}",
            "unsupported x86_64 operation _mm_setzero_ps",
        ),
        (
            "use core::arch::x86_64::{__m128i,_mm_setzero_si128,_mm_setzero_ps}; pub fn op()->__m128i {unsafe{_mm_setzero_si128()}}",
            "mixed intrinsic",
        ),
        (
            "use core::arch::x86_64::*; pub fn op()->__m128 {unsafe{_mm_setzero_ps()}}",
            "unsupported x86_64 operation _mm_setzero_ps",
        ),
        ("pub use std::arch::x86_64;", "private and direct"),
        (
            "use core::arch::x86_64; type V = x86_64::__m128i;
             #[repr(C)] pub struct Envelope { inner: [V; 2] }
             pub extern \"C\" fn accept(_: &Envelope) {}",
            "foreign vector signature",
        ),
        (
            "use core::arch::x86_64; unsafe extern \"C\" { fn give() -> *mut x86_64::__m256; }",
            "foreign vector signature",
        ),
    ] {
        fs::write(p.src.join("lib.rs"), input)?;
        let e = emit::generate(&root, "registry", p, &BTreeMap::new(), &resolver).unwrap_err();
        assert!(format!("{e:#}").contains(reason), "{e:#}");
    }
    Ok(())
}

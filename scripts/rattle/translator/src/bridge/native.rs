//! Check the private C ABI, in addition to Rattle's rustc-checked Rust shim.
//! Generate compile-time checks on both sides. The source inventory and
//! these checks are inputs to review, never permission to trust an import.
use super::*;
use crate::reports::digest_bytes;
use std::{alloc::Layout, collections::BTreeMap, fs, path::Path};
use syn::{Attribute, ForeignItem, Signature};

fn is_c(abi: &syn::Abi) -> bool {
    abi.name.as_ref().is_some_and(|name| name.value() == "C")
}

fn primitive(ty: &Type) -> Result<String> {
    Ok(format!("::core::primitive::{}", data(ty)?))
}

// Keep one representation on either side of the C call. The normalized
// spelling also goes into the generated function-pointer type assertions.
pub(super) fn callback(sig: &syn::TypeBareFn, rustc: bool) -> Result<String> {
    ensure!(
        sig.unsafety.is_none()
            && sig.lifetimes.is_none()
            && sig.variadic.is_none()
            && sig.abi.as_ref().is_some_and(is_c),
        "expected a safe, non-variadic C callback"
    );
    let word = if rustc { primitive } else { data };
    let mut args = vec![];
    for arg in &sig.inputs {
        ensure!(arg.attrs.is_empty(), "conditional callback argument");
        args.push(word(&arg.ty)?);
    }
    let result = match &sig.output {
        ReturnType::Default => String::new(),
        ReturnType::Type(_, ty) => format!(" -> {}", word(ty)?),
    };
    Ok(format!("extern \"C\" fn({}){result}", args.join(", ")))
}

// Both C interfaces use x86-64 SysV. Keep the admissible types separate
// while checking their offsets and tail padding with the same C rules.
pub(crate) fn word_layout(ty: &str) -> Result<Layout> {
    let bytes = match ty {
        "u8" | "i8" | "bool" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" => 4,
        "usize" | "isize" | "u64" | "i64" => 8,
        _ => bail!("unsupported record field"),
    };
    Ok(Layout::from_size_align(bytes, bytes)?)
}

pub(crate) struct RecordLayout {
    fields: Vec<Value>,
    layout: Layout,
}

impl RecordLayout {
    pub(crate) fn new() -> Self {
        Self { fields: vec![], layout: Layout::new::<()>() }
    }

    pub(crate) fn push(&mut self, id: &str, ty: &str, field: Layout) -> Result<usize> {
        // An integer array of length zero still advances the offset
        // to its alignment. An entirely empty record fails in finish.
        let (layout, offset) = self.layout.extend(field)?;
        self.layout = layout;
        self.fields.push(json!({"field":id,"type":ty,"offset":offset}));
        Ok(offset)
    }

    pub(crate) fn finish(self) -> Result<(Value, Layout)> {
        let layout = self.layout.pad_to_align();
        ensure!(layout.size() != 0, "empty record");
        Ok((json!({"size":layout.size(),"alignment":layout.align(),"fields":self.fields}), layout))
    }
}

fn record(item: &syn::ItemStruct) -> Result<(Value, String)> {
    let name = &item.ident;
    let mut record = RecordLayout::new();
    let mut checks = String::new();
    ensure!(
        item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && matches!(item.fields, syn::Fields::Named(_)),
        "expected a concrete named record"
    );
    let repr: Vec<_> = item.attrs.iter().filter(|a| !a.path().is_ident("doc")).collect();
    ensure!(
        repr.len() == 1 && repr[0].path().is_ident("repr") && repr[0].parse_args::<syn::Ident>()? == "C",
        "expected exactly #[repr(C)] on {name}"
    );
    for field in &item.fields {
        ensure!(field.attrs.iter().all(|a| a.path().is_ident("doc")), "conditional record field");
        let id = field.ident.as_ref().context("anonymous field")?;
        let ty = data(&field.ty)?;
        let end = record.push(&id.to_string(), &ty, word_layout(&ty)?)?;
        checks.push_str(&format!("const _: fn(&{name}) -> &::core::primitive::{ty} = |p| &p.{id};\nconst _: () = ::core::assert!(::core::mem::offset_of!({name}, {id}) == {end});\n"));
    }
    let (manifest, layout) = record.finish()?;
    let (size, max) = (layout.size(), layout.align());
    checks.push_str(&format!("const _: () = ::core::assert!(::core::mem::size_of::<{name}>() == {size} && ::core::mem::align_of::<{name}>() == {max});\n"));
    Ok((manifest, checks))
}

#[derive(Default)]
struct Side {
    declarations: BTreeMap<String, String>,
    handles: Names,
    records: BTreeMap<String, Value>,
    structs: Names,
    checks: String,
    callbacks: bool,
}
impl Side {
    fn new(file: &syn::File) -> Result<Self> {
        let mut side = Self::default();
        for i in &file.items {
            if let Item::Struct(s) = i {
                let name = s.ident.to_string();
                ensure!(side.structs.insert(name.clone()), "duplicate struct {name}");
                if s.attrs.iter().any(|a| a.path().is_ident("repr")) {
                    let (layout, tests) = record(s)?;
                    side.records.insert(name, layout);
                    side.checks.push_str(&tests);
                }
            }
        }
        Ok(side)
    }
    fn arg(&mut self, ty: &Type, host: bool) -> Result<(String, String)> {
        if let Type::Ptr(p) = ty {
            let id = scalar(&p.elem)?;
            let mode = if p.mutability.is_some() { "mut" } else { "const" };
            let (actual, wire) = if host && self.structs.contains(&id) && !self.records.contains_key(&id) {
                self.handles.insert(id.clone());
                (id, String::from("::core::ffi::c_void"))
            } else if !host && id == "c_void" {
                self.handles.insert(id);
                ("::core::ffi::c_void".into(), "::core::ffi::c_void".into())
            } else {
                let t = primitive(&p.elem)?;
                (t.clone(), t)
            };
            return Ok((format!("*{mode} {actual}"), format!("*{mode} {wire}")));
        }
        let arg = if let Type::BareFn(f) = ty {
            self.callbacks = true;
            callback(f, true)?
        } else if self.records.contains_key(&scalar(ty)?) {
            scalar(ty)?
        } else {
            primitive(ty)?
        };
        Ok((arg.clone(), arg))
    }
    fn function(&mut self, sig: &Signature, host: bool) -> Result<()> {
        ensure!(
            sig.variadic.is_none()
                && sig.asyncness.is_none()
                && sig.constness.is_none()
                && sig.generics.params.is_empty()
                && sig.generics.where_clause.is_none(),
            "unsupported foreign signature"
        );
        let name = &sig.ident;
        let mut args = vec![];
        for arg in &sig.inputs {
            let FnArg::Typed(a) = arg else { bail!("foreign receiver") };
            ensure!(a.attrs.is_empty(), "conditional foreign parameter");
            args.push(self.arg(&a.ty, host)?);
        }
        let (local, wire): (Vec<_>, Vec<_>) = args.into_iter().unzip();
        let (out, public) = match &sig.output {
            ReturnType::Default => ("()".to_owned(), "()".to_owned()),
            ReturnType::Type(_, ty) => self.arg(ty, host)?,
        };
        self.checks.push_str(&format!("const _: unsafe extern \"C\" fn({}) -> {out} = {name};\n", local.join(", ")));
        ensure!(
            self.declarations
                .insert(name.to_string(), format!("extern \"C\" fn({}) -> {public}", wire.join(", ")))
                .is_none(),
            "duplicate C symbol {name}"
        );
        Ok(())
    }
}
fn export(a: &Attribute) -> bool {
    a.path().is_ident("unsafe") && a.parse_args::<syn::Ident>().is_ok_and(|id| id == "no_mangle")
}

pub(super) fn describe(shim: &syn::File, host: &str, name: &str) -> Result<Value> {
    let file = syn::parse_file(host)?;
    let mut outer = Side::new(shim)?;
    let mut inner = Side::new(&file)?;
    for item in &shim.items {
        let Item::ForeignMod(block) = item else { continue };
        ensure!(is_c(&block.abi) && block.unsafety.is_some(), "expected unsafe extern C declarations");
        for item in &block.items {
            let ForeignItem::Fn(f) = item else { bail!("only functions may be imported") };
            ensure!(f.attrs.iter().all(|a| a.path().is_ident("doc")), "unsupported import attributes");
            outer.function(&f.sig, false)?;
        }
    }
    for item in &file.items {
        if let Item::Fn(f) = item
            && (f.sig.abi.is_some() || f.attrs.iter().any(export))
        {
            ensure!(
                matches!(f.vis, Visibility::Public(_))
                    && f.sig.abi.as_ref().is_some_and(is_c)
                    && f.attrs.iter().filter(|a| export(a)).count() == 1
                    && f.attrs.iter().all(|a| a.path().is_ident("doc") || export(a)),
                "expected plain no_mangle C export"
            );
            inner.function(&f.sig, true)?;
        }
    }
    ensure!(
        !outer.declarations.is_empty() && outer.declarations == inner.declarations,
        "C signature mismatch: {:?} vs {:?}",
        outer.declarations,
        inner.declarations
    );
    ensure!(outer.records == inner.records, "C record layout mismatch");
    ensure!(inner.handles.len() <= 1 && inner.handles.len() == outer.handles.len(), "ambiguous opaque pointer type");
    Ok(json!({"library":name,"host_sha256":digest_bytes(host.as_bytes()),"target":crate::graph::TARGET,
        "signatures":outer.declarations,"opaque":inner.handles,"records":outer.records,
        "host_checks":inner.checks,"shim_checks":outer.checks,"callbacks":outer.callbacks,
        "dependencies":[format!("{name}.rs"),format!("lib{name}.so")],
        "review":"Compile both sets of checks. Review ownership, the implementation, library dependencies and the foreign assumptions."}))
}

pub(super) fn attach(file: &Path, source: &str, out: &mut Value) -> Result<()> {
    let syntax = syn::parse_file(source)?;
    let mut names = vec![];
    for item in &syntax.items {
        let Item::ForeignMod(block) = item else { continue };
        let [attr] = block.attrs.as_slice() else { bail!("one explicit #[link(name = ...)] required") };
        ensure!(attr.path().is_ident("link"), "expected a link attribute");
        let arg = attr.parse_args::<syn::MetaNameValue>()?;
        let syn::Expr::Lit(lit) = arg.value else { bail!("literal library name required") };
        let syn::Lit::Str(library) = lit.lit else { bail!("string library name required") };
        let name = library.value();
        ensure!(
            arg.path.is_ident("name")
                && !name.is_empty()
                && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'),
            "invalid native library name"
        );
        names.push(name);
    }
    if names.is_empty() {
        if out.get("pairs").is_none() {
            let module = file.file_stem().and_then(|n| n.to_str()).context("missing bridge file name")?;
            out["adapter"] = super::adapter::generate(module, source, &syntax, out)?;
        }
        return Ok(());
    }
    let [name] = names.as_slice() else { bail!("use a single native library per bridge") };
    let host = file.with_file_name(format!("{name}.rs"));
    ensure!(host.is_file() && !host.is_symlink() && host != file, "expected a sibling Rust host for the named library");
    out["native"] = describe(&syntax, &fs::read_to_string(host)?, name)?;
    let module = file.file_stem().and_then(|n| n.to_str()).context("missing bridge file name")?;
    out["native"]["bazel"] = json!(rules(module, name)?);
    Ok(())
}

// The importer controls the rattle_binary and its reviewed assumptions.
// The generated half consumes digests of all build inputs plus the exact
// ELF selected by the Cargo side. The output is a fresh declared file.
pub(super) fn rules(module: &str, library: &str) -> Result<String> {
    ensure!(
        module != library
            && module != format!("{library}_checked")
            && module.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'),
        "the shim and native library need distinct Rust names"
    );
    Ok(format!(
        r#"load("@rules_cc//cc:cc_import.bzl", "cc_import")
load("@rules_rust//rust:defs.bzl", "rust_library")

genrule(
    name = "{library}_checked",
    srcs = ["{module}.rs", "{library}.rs", "lib{library}.so", "inputs.sha256", "native.json"],
    outs = ["checked/lib{library}.so"],
    cmd = "(cd $$(dirname $(location inputs.sha256)) && sha256sum --check --status inputs.sha256) && cp $(location lib{library}.so) $@",
)
cc_import(name = "{library}", shared_library = ":{library}_checked")
rust_library(
    name = "{module}",
    srcs = ["{module}.rs"],
    edition = "2024",
    link_deps = [":{library}"],
)
"#
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    const SHIM: &str = r#"
#[repr(C)]
struct Job { kind:u8, offset:u64, len:usize }
#[link(name="native")]
unsafe extern "C" {fn process(job:Job, f:extern "C" fn(u64) -> u32) -> i32;}
pub fn apply(offset:u64,f:extern "C" fn(u64)->u32) -> i32 {
    unsafe {process(Job{kind:2,offset,len:1},f)}
}
"#;
    const HOST: &str = r#"
#[repr(C)]
pub struct Job { kind:u8, offset:u64, len:usize }
#[unsafe(no_mangle)]
pub extern "C" fn process(job:Job, f:extern "C" fn(u64) -> u32) -> i32 {
    f(job.offset) as i32
}
"#;

    #[test]
    fn signatures_and_layout_bind_both_sides() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let file = root.join("bridge.rs");
        let host = root.join("native.rs");
        let mut out = imports("bridge", SHIM)?;
        fs::write(&host, HOST)?;
        attach(&file, SHIM, &mut out)?;
        let n = &out["native"];
        assert_eq!(n["callbacks"], true);
        assert_eq!(n["records"]["Job"]["size"], 24);
        assert_eq!(n["records"]["Job"]["fields"][1]["offset"], 8);
        assert!(n["bazel"].as_str().unwrap().contains("libnative.so"));
        assert!(!n["bazel"].as_str().unwrap().contains("axiom"));
        for (p, src, k) in [(&file, SHIM, "shim_checks"), (&host, HOST, "host_checks")] {
            fs::write(p, format!("{src}\n{}", n[k].as_str().unwrap()))?;
            let result = std::process::Command::new("rustc")
                .args(["--crate-type=lib", "--edition=2024", "--emit=metadata"])
                .arg(p)
                .arg("-o")
                .arg(root.join("output.rmeta"))
                .output()?;
            ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        }
        let shim = syn::parse_file(SHIM)?;
        for bad in [
            HOST.replace("kind:u8, offset:u64", "offset:u64, kind:u8"),
            HOST.replace("len:usize", "len:isize"),
            HOST.replace("-> u32", "-> i32"),
            HOST.replace("-> i32", "-> u32"),
            HOST.replace("repr(C)", "repr(C,packed)"),
            HOST.replace("no_mangle", "export_name=\"other\""),
            HOST.replace("process", "call"),
            HOST.replace("len:usize", "#[cfg(unix)]len:usize"),
            HOST.replace("job:Job", "job:*const Job"),
        ] {
            assert!(describe(&shim, &bad, "native").is_err(), "{bad}");
        }
        let other = describe(&shim, &HOST.replace("f(job.offset)", "f(job.offset+1)"), "native")?;
        assert_ne!(other["host_sha256"], n["host_sha256"]);
        assert_eq!(other["signatures"], n["signatures"]);
        Ok(())
    }
    #[test]
    fn rejects_erased_handles_with_distinct_types_and_changed_access() -> Result<()> {
        let shim = syn::parse_file(r#"unsafe extern "C"{fn a(x:*const c_void)->*mut c_void;}"#)?;
        let host = r#"struct A;struct B;#[unsafe(no_mangle)] pub extern "C" fn a(x:*const A)->*mut A{todo!()}"#;
        describe(&shim, host, "inner")?;
        for bad in [host.replace("*mut A", "*mut B"), host.replace("*const A", "*mut A")] {
            assert!(describe(&shim, &bad, "inner").is_err());
        }
        for arg in ["fn(usize)", "unsafe extern \"C\" fn(u64)", "extern \"C\" fn(&[u8])", "extern \"C-unwind\" fn()"] {
            assert!(imports("call", &format!("pub fn dispatch(f:{arg}){{}}")).is_err())
        }
        Ok(())
    }
}

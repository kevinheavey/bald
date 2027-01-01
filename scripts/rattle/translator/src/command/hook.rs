//! Match an observed callback to a small native implementation before
//! registering it. A closure's source spelling is insufficient. Compile
//! the resolved operation against its own dependency closure, and compare
//! code and undefined references with the host implementation.
use super::*;
use crate::graph::{self, TARGET};
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionKind,
    SymbolKind, elf, read::elf::ElfFile64,
};
use std::process::Command;

#[derive(Eq, PartialEq)]
pub(super) struct Hook {
    pub(super) body: usize,
    pub(super) end: usize,
    pub(super) builder: String,
    pub(super) captured: String,
    pub(super) operation: Operation,
}

#[derive(Eq, PartialEq, Ord, PartialOrd, serde::Serialize)]
pub(super) struct Operation {
    pub(super) unit: String,
    pub(super) record: String,
    pub(super) function: String,
    pub(super) initializer: String,
}

fn path(name: &str) -> Result<()> {
    let tree: syn::Path = syn::parse_str(name)?;
    let mut exact = String::new();
    for part in tree.segments {
        ensure!(part.arguments.is_empty(), "generic path in process hook");
        exact.push_str("::");
        exact.push_str(&part.ident.to_string());
    }
    ensure!(exact == name, "noncanonical process hook path");
    Ok(())
}

impl Hook {
    pub(super) fn replacement(&self, code: &str, start: usize) -> Result<String> {
        let before = code.get(start..self.body).context("invalid process hook prefix")?;
        let original = code.get(self.body..self.end).context("invalid process hook closure")?;
        let next = code[self.end..].split('\n').next().unwrap_or_default();
        syn::parse_str::<syn::Ident>(&self.builder)?;
        syn::parse_str::<syn::Ident>(&self.captured)?;
        ensure!(
            before == format!("{}.pre_exec(", self.builder) && original.ends_with(')'),
            "expected a direct pre_exec statement"
        );
        ensure!(original.contains('\n') || next.trim() == ";", "process hook would move following source");
        // No lines may be inserted or deleted. The original closure
        // remains in the macro invocation for the Rust MIR comparison.
        Ok(format!("::rt_command::pre_exec_affinity!({}, {}, ", self.builder, self.captured))
    }
}

impl Operation {
    fn source(&self) -> Result<String> {
        let Self { unit, record, function, initializer } = self;
        let name = syn::parse_str::<syn::Ident>(unit)?;
        ensure!(name.to_string() == *unit, "unexpected crate name");
        path(record)?;
        path(function)?;
        let argument = if initializer == "-" {
            "0i32".to_owned()
        } else {
            path(initializer)?;
            format!("::{unit}{initializer}(0i32)")
        };
        // The checked move capture is passed by shared reference in the
        // native hook. Use the same borrow on both sides. No rustc layout
        // for the closure itself is assumed at this boundary.
        Ok(format!(
            r#"{HOST}

#[unsafe(no_mangle)]
pub extern "C" fn compare_original(mask: &::{unit}{record}) {{
    let _ = ::{unit}{function}({argument}, mask);
}}

#[unsafe(no_mangle)]
pub extern "C" fn compare_host(words: &affinity::Words) {{
    affinity::apply(words)
}}
"#
        ))
    }

    pub(super) fn verify(&self, p: &Package, resolver: &Resolver<'_>) -> Result<Value> {
        ensure!(TARGET == "x86_64-unknown-linux-gnu", "unsupported affinity hook ABI");
        let source = self.source()?;
        let mut deps = p.deps.iter().filter(|d| ident(d) == self.unit);
        let dep = deps.next().context("missing direct process hook dependency")?;
        ensure!(deps.next().is_none(), "ambiguous process hook dependency");
        let graph = resolver.reference_graph();
        ensure!(
            graph.keys().filter(|name| ident(name) == self.unit).count() == 1,
            "ambiguous reference crate for process hook"
        );
        let needed = graph::closure(graph, std::slice::from_ref(dep))?;
        let temp = tempfile::tempdir()?;
        let dir = temp.path();
        let search = format!("dependency={}", dir.display());
        let mut inputs = BTreeMap::new();
        for key in graph::order(graph).iter().filter(|key| needed.contains(*key)) {
            let name = ident(key);
            let unit = &graph[key];
            ensure!(inputs.insert(name.clone(), key.clone()).is_none(), "duplicate reference library for hook");
            let mut build = crate::compare::reference_library(dir, &search, &name, unit, resolver)?;
            compile(&mut build).with_context(|| format!("building native comparison dependency {key}"))?;
        }
        let input = dir.join("comparison.rs");
        let out = dir.join("comparison.o");
        fs::write(&input, &source)?;
        let mut cmd = Command::new("rustc");
        cmd.args(["--edition=2024", "--crate-type=lib", "--target", TARGET, "--emit=obj", "-L", &search])
            .arg("--extern")
            .arg(format!("{}={}", self.unit, dir.join(format!("lib{}.rlib", self.unit)).display()))
            .arg(&input)
            .arg("-o")
            .arg(&out);
        compile(&mut cmd)?;
        let object = fs::read(&out)?;
        let (bytes, relocations) = compare(&object)?;
        Ok(json!({"operation":self,"reference_units":inputs,"target":TARGET,
            "comparison_source_sha256":digest_bytes(source.as_bytes()),"text_sha256":digest_bytes(&bytes),
            "text_bytes":bytes.len(),"relocations":relocations}))
    }
}

fn compile(cmd: &mut Command) -> Result<()> {
    // Make small wrapper bodies available across crates. If they remain
    // calls to Rust, the relocation comparison below will refuse them.
    let run = cmd
        .env("RUSTC_BOOTSTRAP", "1")
        .args([
            "-Copt-level=3",
            "-Ccodegen-units=1",
            "-Zalways-encode-mir=yes",
            "-Zcross-crate-inline-threshold=always",
            "-Zinline-mir=yes",
            "-Zinline-mir-threshold=1000",
        ])
        .output()?;
    ensure!(run.status.success(), "could not compile native hook comparison: {}", String::from_utf8_lossy(&run.stderr));
    Ok(())
}

type Code = (Vec<u8>, BTreeMap<u64, String>);

fn compare(object: &[u8]) -> Result<Code> {
    let file = ElfFile64::<object::LittleEndian>::parse(object)?;
    ensure!(
        file.kind() == ObjectKind::Relocatable
            && file.architecture() == Architecture::X86_64
            && file.is_little_endian(),
        "expected a Linux x86-64 relocatable hook comparison"
    );
    let code = |name: &str| -> Result<Code> {
        let mut found = file.symbols().filter(|s| s.name() == Ok(name));
        let symbol = found.next().context("missing process hook symbol")?;
        ensure!(
            found.next().is_none()
                && symbol.kind() == SymbolKind::Text
                && symbol.is_definition()
                && symbol.is_global()
                && !symbol.is_weak(),
            "unexpected process hook definition"
        );
        let section = file.section_by_index(symbol.section_index().context("missing hook body")?)?;
        ensure!(
            section.kind() == SectionKind::Text
                && section.address() == symbol.address()
                && section.size() == symbol.size()
                && symbol.size() > 0,
            "expected an isolated process hook function"
        );
        let mut calls = BTreeMap::new();
        for (offset, relocation) in section.relocations() {
            let RelocationTarget::Symbol(i) = relocation.target() else { bail!("unexpected process hook reference") };
            let target = file.symbol_by_index(i)?;
            ensure!(
                target.is_undefined()
                    && !target.is_weak()
                    && target.is_global()
                    && relocation.addend() == -4
                    && matches!(relocation.flags(), RelocationFlags::Elf { r_type: elf::R_X86_64_GOTPCREL })
                    && offset.checked_add(4).is_some_and(|end| end <= symbol.size()),
                "unexpected process hook relocation"
            );
            ensure!(calls.insert(offset, target.name()?.to_owned()).is_none(), "overlapping process hook relocations");
        }
        ensure!(
            calls.values().map(String::as_str).eq(["sched_setaffinity", "__errno_location"]),
            "unexpected calls from native process hook"
        );
        Ok((section.data()?.to_vec(), calls))
    };
    let original = code("compare_original")?;
    let host = code("compare_host")?;
    ensure!(original == host, "native process hook differs from its Rust source");
    Ok(original)
}

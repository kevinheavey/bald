//! GNU/Linux process startup with glibc's actual init array. The hosted
//! Rattle library and main must share a runtime, a heap and every static.
use super::*;
use crate::{reports::digest_bytes, storage::at};
use std::path::PathBuf;
use syn::spanned::Spanned;

pub(super) const MANIFEST: &str = "startup.json";

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Startup {
    entry: usize,
    file: PathBuf,
    slot: usize,
    name: String,
    function: String,
    target: PathBuf,
    offset: usize,
}

pub(super) fn capture(src: &Path, raw: &str) -> Result<Option<Startup>> {
    ensure!(raw.lines().next_back() == Some("entry-complete"), "incomplete startup inventory");
    let mut lines = raw.lines().filter(|l| l.starts_with("startup-"));
    let Some(slot) = lines.next() else { return Ok(None) };
    let fields: Vec<_> = slot.split('\t').collect();
    let ["startup-slot", loc, name, point, function] = fields.as_slice() else {
        anyhow::bail!("expected a retained .init_array slot with a local extern C function")
    };
    let entry = lines
        .next()
        .and_then(|l| l.strip_prefix("startup-entry\t"))
        .context("requires a single constructor and a private, unreferenced fn main()")?;
    let (main, entry) = at(src, entry)?;
    let (file, slot) = at(src, loc)?;
    let (target, offset) = at(src, point)?;
    ensure!(lines.next().is_none() && main == src.join("main.rs"), "ambiguous program entry point");
    Ok(Some(Startup { entry, file, slot, name: (*name).into(), function: (*function).into(), target, offset }))
}

fn section(attr: &syn::Attribute) -> bool {
    let meta = if attr.path().is_ident("unsafe") {
        let Ok(m) = attr.parse_args::<syn::Meta>() else { return false };
        m
    } else {
        attr.meta.clone()
    };
    matches!(meta,syn::Meta::NameValue(pair) if pair.path.is_ident("link_section")
        && matches!(&pair.value, syn::Expr::Lit(lit) if matches!(&lit.lit, syn::Lit::Str(s) if s.value()==".init_array")))
}

fn blank(text: &mut String, attr: &syn::Attribute) -> Result<()> {
    let range = attr.span().byte_range();
    let bytes = text[range.clone()].bytes().map(|v| if matches!(v, b'\r' | b'\n') { v } else { b' ' }).collect();
    text.replace_range(range, &String::from_utf8(bytes)?);
    Ok(())
}

impl Startup {
    // Keep the slot and its typed initializer. Remove just the two ELF
    // attributes. The loader will instead call an exported trampoline in
    // the same module. It invokes that exact function pointer once.
    fn adapt(&self, src: &Path, prefix: &str, allocator: bool) -> Result<()> {
        let mut source = fs::read_to_string(&self.file)?;
        let syntax = syn::parse_file(&source)?;
        let item = syntax
            .items
            .iter()
            .find_map(|i| match i {
                syn::Item::Static(s) if s.ident.span().byte_range().start == self.slot => Some(s),
                _ => None,
            })
            .context("constructor must be declared at file scope")?;
        ensure!(
            item.ident == self.name
                && matches!(item.vis, syn::Visibility::Inherited)
                && matches!(item.mutability, syn::StaticMutability::None)
                && matches!(item.expr.as_ref(), syn::Expr::Path(..))
                && item.attrs.len() == 2
                && item.attrs.iter().any(section)
                && item.attrs.iter().any(|a| matches!(&a.meta, syn::Meta::Path(path) if path.is_ident("used"))),
            "expected a private #[used] .init_array slot"
        );
        ensure!(!source.contains(prefix), "startup export collision");
        for attr in &item.attrs {
            blank(&mut source, attr)?;
        }
        let slot = &self.name;
        source.push_str(&format!(
            "\n#[unsafe(export_name = \"{prefix}_init\")]\nextern \"C\" fn {prefix}_init() {{ {slot}(); }}\n"
        ));
        syn::parse_file(&source)?;
        let root = src.join("main.rs");
        let mut program = if self.file == root {
            source
        } else {
            fs::write(&self.file, source)?;
            fs::read_to_string(&root)?
        };
        let syntax = syn::parse_file(&program)?;
        let main = syntax
            .items
            .iter()
            .find_map(|i| match i {
                syn::Item::Fn(f) if f.sig.ident.span().byte_range().start == self.entry => Some(f),
                _ => None,
            })
            .context("entry point must be declared at file scope")?;
        let sig = &main.sig;
        ensure!(
            sig.ident == "main"
                && matches!(main.vis, syn::Visibility::Inherited)
                && sig.asyncness.is_none()
                && sig.abi.is_none()
                && sig.unsafety.is_none()
                && sig.constness.is_none()
                && sig.generics.params.is_empty()
                && sig.inputs.is_empty()
                && matches!(sig.output, syn::ReturnType::Default)
                && main
                    .attrs
                    .iter()
                    .all(|a| ["allow", "warn", "deny", "expect", "doc"].iter().any(|key| a.path().is_ident(key))),
            "unsupported main signature or attributes"
        );
        // A four-byte identifier keeps even the columns of the body.
        let entry = "_br0";
        let range = sig.ident.span().byte_range();
        ensure!(
            !program.contains(entry)
                && &program[range.clone()] == "main"
                && (self.file == root || !program.contains(prefix)),
            "startup symbol collision"
        );
        program.replace_range(range, entry);
        program.push_str(&format!(
            "\n#[unsafe(export_name = \"{prefix}_launch\")]\nextern \"C\" fn {prefix}_launch() {{ {entry}(); }}\n"
        ));
        if !allocator {
            program.push_str(&format!(
                "\n#[global_allocator]\nstatic {prefix}_heap: std::alloc::Heap = std::alloc::Heap;\n"
            ));
        }
        syn::parse_file(&program)?;
        fs::write(root, program)?;
        Ok(())
    }

    pub(super) fn install(self, src: &Path, allocator: bool, native: &[String]) -> Result<(String, Value)> {
        let stage = src.parent().context("missing staging directory")?;
        let digest = emit::hash(src)?;
        let prefix = format!("__bald_start_{}", &digest[..24]);
        self.adapt(src, &prefix, allocator)?;
        let host = format!(
            r#"#include <features.h>
#if !defined(__x86_64__) || !defined(__linux__) || !defined(__GLIBC__) || defined(__ILP32__)
#error "GNU/Linux x86-64 startup ABI required"
#endif
extern void {prefix}_launch(void);
int main(void) {{
    {prefix}_launch();
    return 0;
}}
"#
        );
        let slot = format!(
            r#".section .init_array,"aw",@init_array
.p2align 3
.quad {prefix}_init
.section .note.GNU-stack,"",@progbits
"#
        );
        fs::write(stage.join("launcher.c"), &host)?;
        fs::write(stage.join("constructor.s"), &slot)?;
        let host_hash = digest_bytes(host.as_bytes());
        let slot_hash = digest_bytes(slot.as_bytes());
        let check = format!(
            r#"genrule(
    name = "checked_launcher",
    srcs = ["launcher.c", "constructor.s"],
    outs = ["checked/launcher.c", "checked/constructor.s"],
    cmd = "cp $(location launcher.c) $(location checked/launcher.c) && cp $(location constructor.s) $(location checked/constructor.s) && (printf '%s\\n' '{host_hash}  $(location checked/launcher.c)' '{slot_hash}  $(location checked/constructor.s)' | sha256sum -c --quiet -)",
)
"#
        );
        let edit = json!({"rule":"ELF startup constructor","classification":"foreign",
            "target":graph::TARGET,"slot":self.name,"slot_file":self.file.strip_prefix(src)?,"slot_offset":self.slot,
            "callback":self.function,"callback_file":self.target.strip_prefix(src)?,"callback_offset":self.offset,
            "main_offset":self.entry,"custom_allocator":allocator,"export_prefix":prefix,"native":native,
            "source_sha256":digest,"output_sha256":emit::hash(src)?,
            "launcher_sha256":host_hash,"constructor_sha256":slot_hash,
            "verification":"Both Rust builds select the same retained pointer and callback, including its evaluated relocation.",
            "limit":"A glibc executable invokes this constructor before main. The hosted runtime, initialization order with other archives and final image require runtime checks."});
        crate::save_json(&stage.join(MANIFEST), &edit)?;
        Ok((check, edit))
    }
}

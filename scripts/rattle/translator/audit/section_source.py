"""Apply the focused storage boundary to the release section parser."""
from hashlib import sha256
from pathlib import Path

CASE = Path(__file__).with_name("shards")
SECTIONS = "4c57cb995ffede88246c4244758efa18e521e12a5348ffebd7881c54a4529bb4"
PAR = "a9477707425ca357b64d7d87586a7e87f1fcd3ceb34e09cb971d081e6b5cfc16"


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(("review section projection", before))
    return text.replace(before, after)


def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(("review the section input", path))
    return data.decode()


def adapter(main, repo):
    # Use the original new, get and get_or_init, with the actual Bald
    # Rayon BlockingSection entered and dropped by our scheduling host.
    par = checked(repo / "crates/bald-par/src/lib.rs", PAR)
    cell = par[par.index("pub struct Once<T>"):par.index("    pub fn get_mut(&mut self)")]
    method = "    pub fn get_or_init(&self, init: impl FnOnce() -> T + Send) -> &T {"
    current = par.index(method)
    cell += par[current:par.index("\n}", current) + 2]
    addition = "mod bald_par {\n    use crate::rayon;\n    #[derive(Debug)]\n" + cell + "\n"
    return once(main, "mod bald_par {", addition)


def parser(repo, elf_types, *, translated_pool=False):
    src = checked(repo / "crates/bald-input-decompress/src/sections.rs", SECTIONS)
    src = src[src.index("use rustc_hash::FxHashMap;"):src.index("#[cfg(test)]")]
    # Preserve the parser, error ordering, map, real OnceLock, worker
    # closures and Arc sharing. Bound the ownership changes to the two
    # policy reads, storage of ready data and the returned override map.
    changes = [
        ("Ready(&'a [u8]),", "Ready(Ready<'a>),"),
        ("(Contents::Ready(bytes), align)", "(Contents::Ready(Ready::Borrowed(bytes)), align)"),
        ("Contents::Ready(bytes) => bytes.len()", "Contents::Ready(bytes) => bytes.bytes().len()"),
        ("Contents::Ready(bytes) => Ok(*bytes)", "Contents::Ready(bytes) => Ok(bytes.bytes())"),
        ("Contents::Ready(raw)", "Contents::Ready(Ready::Borrowed(raw))"),
        ("Contents::Ready(storage.retain(stream.decode_eager(par)?))",
         "Contents::Ready(Ready::Decoded(Arc::new(stream.decode_eager(par)?)))"),
        ("bald_error::implementation::message(e.clone())", "crate::msg(e.clone())"),
        ("    // SAFETY: metadata teardown never reads the borrowed input data.\n"
         "    Ok((!sections.0.is_empty()).then(|| storage.with_arena(|arena| &*unsafe { arena.boxed_borrowed(sections) })))",
         "    Ok((!sections.0.is_empty()).then_some(sections))"),
    ]
    for before, after in changes:
        src = once(src, before, after)
    for before, after in [("storage: &'link LinkStorage", "storage: &Policy"),
                          ("Option<&'link Overrides<'link>>", "Option<Overrides<'link>>")]:
        if src.count(before) != 2:
            raise ValueError(("review parse and parse_for_link", before))
        src = src.replace(before, after)
    constants = [s for s in elf_types.splitlines() if s.startswith(("pub const SHF_ALLOC:", "pub const SHT_PROGBITS:"))]
    if len(constants) != 2:
        raise ValueError("review ELF section constants")
    policy = (CASE / "policy.rs").read_text()
    imports = "use crate::{bald_par, rayon, Context, Policy, Ready, Result, Shdr, SHF_COMPRESSED};"
    if translated_pool:
        # These imports are the real traits from the selected release.
        # The caller already runs inside Par::install.
        imports = ("use bald_par::ParIteratorExt as _;\nuse rayon::prelude::*;\n"
                   "use crate::{Context, Policy, Ready, Result, Shdr, SHF_COMPRESSED};")
        policy = policy[:policy.index("fn with_object")] + policy[policy.index("#[derive(Clone, Debug)]"):]
    return "\n".join([policy, "mod sections {", imports, *constants, src, "}"])

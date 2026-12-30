//! What the walk starts with: sections that stay without a reference, and
//! those of the names that a link needs.
use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_gc_bindings::Bindings;
use bald_pe_gnu_reach::keep;
use bald_pe_write_types::InputSectionRef;

/// The entry point and the directories of the C runtime. The i386 spellings
/// carry one more underscore.
pub(crate) fn fixed(entry: &[u8], i386: bool) -> [&[u8]; 3] {
    if i386 { [entry, b"__tls_used", b"__load_config_used"] } else { [entry, b"_tls_used", b"_load_config_used"] }
}

/// The sections of `object`, the one at `oi`, that selection kept and that
/// stay without a reference. `gnu_ld` has whether a script replaces that of
/// GNU ld. `also` tells what else stays, by its number.
pub(crate) fn sections(
    oi: usize,
    object: &CoffObject<'_>,
    kept: &[bool],
    roles: &[Option<Comdat>],
    gnu_ld: Option<bool>,
    also: impl Fn(usize) -> bool,
) -> Vec<InputSectionRef> {
    let mut roots = Vec::new();
    for (si, role) in roles.iter().enumerate() {
        if kept[si] && (stays(object, si, role, gnu_ld) || also(si)) {
            roots.push(InputSectionRef::from_indices_unchecked(oi, si));
        }
    }
    roots
}

fn stays(object: &CoffObject<'_>, si: usize, role: &Option<Comdat>, gnu_ld: Option<bool>) -> bool {
    match gnu_ld {
        Some(replacement) => keep::section(object.section_name_at(si), replacement),
        None => role.is_none(),
    }
}

/// Add the sections of `names` that nothing had reached.
pub(crate) fn queue<'n>(
    names: impl Iterator<Item = &'n [u8]>,
    bindings: &Bindings<'_, '_>,
    mut reach: impl FnMut(InputSectionRef) -> bool,
    work: &mut Vec<InputSectionRef>,
) {
    for name in names {
        if let Some(target) = bindings.resolve(name)
            && reach(target)
        {
            work.push(target);
        }
    }
}

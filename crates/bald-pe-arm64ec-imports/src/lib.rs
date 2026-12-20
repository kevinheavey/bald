//! ARM64EC imports, as lld-link 23 names them (`ImportFile::parse`). An
//! ARM64EC image has two import address tables: the regular one, which the
//! loader fills, and an auxiliary one ARM64 code can call through, which
//! starts out pointing at each function's `__impchk_` thunk. A function
//! import `f` defines `f`, an x64 thunk through the regular table; `#f`, an
//! ARM64EC thunk through the auxiliary one; `__impchk_f`, which calls the
//! regular table's entry through `__icall_helper_arm64ec`; `__imp_f`, the
//! auxiliary table's entry, and `__imp_aux_f`, the regular one's (for x64
//! code, `__imp_f` is the regular one's too); and `__auximpcopy_f`, the
//! entry of the auxiliary table's copy. A data import's `__imp_` and
//! `__imp_aux_` names are the other way round.

pub mod exports;

/// The function every `__impchk_` thunk calls, which an ARM64EC link with a
/// function import roots (`LinkerDriver::pullArm64ECIcallHelper`).
pub const ICALL_HELPER: &[u8] = b"__icall_helper_arm64ec";

/// The import types of a short import's header.
pub const CODE: u16 = 0;
pub const CONST: u16 = 2;

/// What a name an import defines stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// `f`: a function's x64 thunk, or a constant's value.
    Thunk,
    /// `#f`: a function's ARM64EC thunk.
    AuxThunk,
    /// `__impchk_f`: a function's check thunk.
    Check,
    /// An entry of the regular import address table.
    Iat,
    /// An entry of the auxiliary import address table.
    AuxIat,
    /// An entry of the auxiliary table's copy.
    AuxCopy,
}

/// The names an ARM64EC link's import of `name`, of import type `kind`,
/// defines.
pub fn defined_names(name: &[u8], kind: u16) -> Vec<Vec<u8>> {
    let mut names = vec![
        [b"__imp_".as_slice(), name].concat(),
        [b"__imp_aux_".as_slice(), name].concat(),
        [b"__auximpcopy_".as_slice(), name].concat(),
    ];
    if kind == CODE || kind == CONST {
        names.push(name.to_vec());
    }
    if kind == CODE {
        names.extend(bald_pe_arm64ec_names::mangled(name));
        names.push([b"__impchk_".as_slice(), name].concat());
    }
    names
}

/// The ARM64EC thunk's name of function import `name`, in an ARM64EC link.
pub fn aux_thunk(arm64ec: bool, name: &[u8]) -> Option<Vec<u8>> {
    arm64ec.then(|| bald_pe_arm64ec_names::mangled(name)).flatten()
}

/// Drop the weak and anti-dependency aliases of names the link's imports
/// define: an import's definition replaces such an alias (lld-link's
/// symbol table), as an object's does.
pub fn drop_shadowed_aliases<'a, 'i>(
    imports: impl Iterator<Item = (&'i [u8], u16)>,
    by_source: &mut rustc_hash::FxHashMap<&'a [u8], &'a [u8]>,
    aliases: &mut Vec<(&'a [u8], &'a [u8])>,
) {
    let names: rustc_hash::FxHashSet<Vec<u8>> = imports.flat_map(|(name, kind)| defined_names(name, kind)).collect();
    if names.is_empty() {
        return;
    }
    by_source.retain(|name, _| !names.contains(*name));
    aliases.retain(|(name, _)| !names.contains(*name));
}

/// The import `name` names, by one of the names an ARM64EC link's import
/// defines, and what it stands for there. `kind` gives an import's type,
/// `None` for a name the link imports nothing by.
pub fn classify<'n>(name: &'n [u8], kind: impl Fn(&[u8]) -> Option<u16>) -> Option<(std::borrow::Cow<'n, [u8]>, Role)> {
    use std::borrow::Cow;
    let code = |name: &[u8]| kind(name) == Some(CODE);
    if let Some(slot) = name.strip_prefix(b"__imp_") {
        // An import named `aux_f` is `__imp_aux_f`'s first.
        if let Some(import) = kind(slot) {
            return Some((Cow::Borrowed(slot), if import == CODE { Role::AuxIat } else { Role::Iat }));
        }
        let aux = slot.strip_prefix(b"aux_")?;
        let import = kind(aux)?;
        return Some((Cow::Borrowed(aux), if import == CODE { Role::Iat } else { Role::AuxIat }));
    }
    for (prefix, role) in [(b"__impchk_".as_slice(), Role::Check), (b"__auximpcopy_", Role::AuxCopy)] {
        if let Some(import) = name
            .strip_prefix(prefix)
            .filter(|import| if role == Role::Check { code(import) } else { kind(import).is_some() })
        {
            return Some((Cow::Borrowed(import), role));
        }
    }
    if let Some(import) = kind(name) {
        return (import == CODE || import == CONST).then_some((Cow::Borrowed(name), Role::Thunk));
    }
    let plain = bald_pe_arm64ec_names::demangled(name)?;
    code(&plain).then_some((Cow::Owned(plain), Role::AuxThunk))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_follow_lld_link() {
        let kind = |name: &[u8]| match name {
            b"func" => Some(CODE),
            b"data" => Some(1),
            _ => None,
        };
        let role = |name: &[u8]| classify(name, kind).map(|(import, role)| (import.into_owned(), role));
        assert_eq!(role(b"__imp_func"), Some((b"func".to_vec(), Role::AuxIat)));
        assert_eq!(role(b"__imp_aux_func"), Some((b"func".to_vec(), Role::Iat)));
        assert_eq!(role(b"__imp_data"), Some((b"data".to_vec(), Role::Iat)));
        assert_eq!(role(b"__imp_aux_data"), Some((b"data".to_vec(), Role::AuxIat)));
        assert_eq!(role(b"#func"), Some((b"func".to_vec(), Role::AuxThunk)));
        assert_eq!(role(b"func"), Some((b"func".to_vec(), Role::Thunk)));
        assert_eq!(role(b"__impchk_func"), Some((b"func".to_vec(), Role::Check)));
        assert_eq!(role(b"__impchk_data"), None);
        assert_eq!(role(b"__auximpcopy_data"), Some((b"data".to_vec(), Role::AuxCopy)));
        assert_eq!(role(b"data"), None);
        assert_eq!(role(b"#data"), None);
        let names = defined_names(b"func", CODE);
        assert!(names.iter().any(|name| name == b"#func") && names.iter().any(|name| name == b"__impchk_func"));
    }
}

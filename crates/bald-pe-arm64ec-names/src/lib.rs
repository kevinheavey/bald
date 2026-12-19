//! ARM64EC function names, as LLVM spells them (`Mangler.cpp`): an ARM64EC
//! function `f` is `#f`, a C++ one has `$$h` after its qualified name
//! (`?f@@$$hYAXXZ`), and its plain spelling names it for x64 callers.

/// The ARM64EC spelling of function `name`, or `None` when `name` already is
/// one or is a C++ name the demangler cannot read
/// (`getArm64ECMangledFunctionName`).
pub fn mangled(name: &[u8]) -> Option<Vec<u8>> {
    match name.first()? {
        b'#' => None,
        b'?' => {
            if contains(name, b"$$h") {
                return None;
            }
            // An MD5 name, `??@<32 characters>@`, takes the tag at its end.
            if name.starts_with(b"??@") && name.ends_with(b"@") {
                return Some([name, b"$$h@"].concat());
            }
            let at = bald_msvc_reader::State::default().qualified_name_end(name)?;
            Some([&name[..at], b"$$h", &name[at..]].concat())
        }
        _ => Some([b"#", name].concat()),
    }
}

/// The plain spelling of ARM64EC function `name`, or `None` when it has no
/// ARM64EC spelling (`getArm64ECDemangledFunctionName`).
pub fn demangled(name: &[u8]) -> Option<Vec<u8>> {
    match name.first()? {
        b'#' => Some(name[1..].to_vec()),
        b'?' => {
            if name.starts_with(b"??@") && name.ends_with(b"@$$h@") {
                return Some(name[..name.len() - 4].to_vec());
            }
            let at = find(name, b"$$h")?;
            (at + 3 < name.len()).then(|| [&name[..at], &name[at + 3..]].concat())
        }
        _ => None,
    }
}

/// Whether `name` is an ARM64EC function's spelling
/// (`isArm64ECMangledFunctionName`).
pub fn is_mangled(name: &[u8]) -> bool {
    match name.first() {
        Some(b'#') => true,
        Some(b'?') => contains(name, b"$$h"),
        _ => false,
    }
}

/// The other spelling of a function's name: the ARM64EC one of a plain name,
/// the plain one of an ARM64EC name.
pub fn pair(name: &[u8]) -> Option<Vec<u8>> {
    mangled(name).or_else(|| demangled(name))
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|window| window == needle)
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    find(haystack, needle).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_names_take_a_hash() {
        assert_eq!(mangled(b"func").as_deref(), Some(&b"#func"[..]));
        assert_eq!(mangled(b"#func"), None);
        assert_eq!(demangled(b"#func").as_deref(), Some(&b"func"[..]));
        assert_eq!(demangled(b"func"), None);
        assert!(is_mangled(b"#func") && !is_mangled(b"func"));
    }

    #[test]
    fn cpp_names_take_the_tag_after_their_qualified_name() {
        assert_eq!(mangled(b"?func@@YAXXZ").as_deref(), Some(&b"?func@@$$hYAXXZ"[..]));
        assert_eq!(mangled(b"?f@ns@@YAHH@Z").as_deref(), Some(&b"?f@ns@@$$hYAHH@Z"[..]));
        assert_eq!(demangled(b"?func@@$$hYAXXZ").as_deref(), Some(&b"?func@@YAXXZ"[..]));
        assert_eq!(mangled(b"?func@@$$hYAXXZ"), None);
        assert!(is_mangled(b"?func@@$$hYAXXZ"));
        // LLVM's demangler cannot read it: no ARM64EC spelling.
        assert_eq!(mangled(b"?func"), None);
        assert_eq!(demangled(b"?func"), None);
    }

    #[test]
    fn md5_names_take_the_tag_at_their_end() {
        let plain = b"??@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa@";
        let ec = b"??@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa@$$h@";
        assert_eq!(mangled(plain).as_deref(), Some(&ec[..]));
        assert_eq!(demangled(ec).as_deref(), Some(&plain[..]));
    }
}

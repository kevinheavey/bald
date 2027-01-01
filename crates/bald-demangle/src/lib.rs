mod dlang;
mod rust_wrap;

/// GNU strips target-label prefixes, then tries Rust before Itanium.
/// Like `bfd_demangle`, a `@VERSION` suffix is cut off and put back.
pub fn gnu(name: &[u8]) -> Option<String> {
    if let Some(at) = name.iter().position(|&b| b == b'@') {
        let mut text = gnu_unversioned(&name[..at])?;
        text.push_str(&String::from_utf8_lossy(&name[at..]));
        return Some(text);
    }
    gnu_unversioned(name)
}

fn gnu_unversioned(name: &[u8]) -> Option<String> {
    if name.starts_with(b"_Z") && !legacy_rust(name) {
        return bald_itanium_demangle::demangle(name);
    }
    let prefix = name.iter().take_while(|&&b| matches!(b, b'.' | b'$')).count();
    let input = &name[prefix..];
    let result = if input.starts_with(b"_R") {
        let input = &input[..input.iter().position(|&b| b == b'.').unwrap_or(input.len())];
        rust(input).or_else(|| rust(&rust_wrap::normalize(input)?))
    } else if legacy_rust(input) {
        rust(&input[..legacy_rust_end(input)])
    } else {
        None
    }
    .or_else(|| bald_itanium_demangle::demangle(input))?;
    Some(prefixed(&name[..prefix], result))
}

/// LLVM tries non-Microsoft names, retries after one underscore, then MSVC.
pub fn llvm(name: &[u8]) -> Option<String> {
    if name.starts_with(b"_Z") {
        return bald_itanium_demangle::demangle_llvm(name);
    }
    non_microsoft::<true>(name).or_else(|| non_microsoft::<false>(name.strip_prefix(b"_")?)).or_else(|| {
        if !name.starts_with(b"?") && !name.starts_with(b".?") {
            return None;
        }
        bald_msvc_demangle::demangle(name)
    })
}

/// Append an LLVM name while reusing Microsoft's parser scratch storage.
pub fn llvm_into(name: &[u8], msvc: &mut bald_msvc_demangle::Demangler, out: &mut Vec<u8>) -> bool {
    if let Some(text) = non_microsoft::<true>(name).or_else(|| non_microsoft::<false>(name.strip_prefix(b"_")?)) {
        out.extend_from_slice(text.as_bytes());
        true
    } else {
        (name.starts_with(b"?") || name.starts_with(b".?")) && msvc.demangle(name, out)
    }
}

/// Where libiberty's legacy Rust symbol ends: at the last `E` that ends the
/// name or is followed by a `.suffix`.
fn legacy_rust_end(input: &[u8]) -> usize {
    let mut len = input.len();
    let mut dot_suffix = true;
    while len > 0 && !(dot_suffix && input[len - 1] == b'E') {
        dot_suffix = input[len - 1] == b'.';
        len -= 1;
    }
    len
}

/// libiberty's legacy Rust test: `_ZN...17h<16 lowercase hex digits>E`, the
/// hash using at least five distinct digits.
#[inline]
fn legacy_rust(input: &[u8]) -> bool {
    if !input.starts_with(b"_ZN") {
        return false;
    }
    let end = legacy_rust_end(input);
    if end < 24 || !input[end - 20..].starts_with(b"17h") {
        return false;
    }
    let mut seen = 0u16;
    for &b in &input[end - 17..end - 1] {
        match b {
            b'0'..=b'9' => seen |= 1 << (b - b'0'),
            b'a'..=b'f' => seen |= 1 << (b - b'a' + 10),
            _ => return false,
        }
    }
    seen.count_ones() >= 5
}

/// What rustc-demangle prints in place of the rest of a broken v0 name.
const BROKEN: [&str; 3] = ["{invalid syntax}", "{recursion limit reached}", "{size limit reached}"];

/// Takes a name's text until it turns out to be broken. rustc-demangle goes
/// on behind an error, and may print the rest over and over, up to 1 MB.
struct Unbroken(String);

impl std::fmt::Write for Unbroken {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        if BROKEN.contains(&text) {
            return Err(std::fmt::Error);
        }
        self.0.push_str(text);
        Ok(())
    }
}

fn rust(name: &[u8]) -> Option<String> {
    use std::fmt::Write as _;
    let name = rustc_demangle::try_demangle(std::str::from_utf8(name).ok()?).ok()?;
    let mut text = Unbroken(String::new());
    write!(text, "{name:#}").ok()?;
    // rustc-demangle reports a v0 error it meets while printing inline;
    // libiberty and LLVM reject the whole symbol.
    (!BROKEN.iter().any(|marker| text.0.contains(marker))).then_some(text.0)
}

fn prefixed(prefix: &[u8], text: String) -> String {
    if prefix.is_empty() { text } else { format!("{}{text}", String::from_utf8_lossy(prefix)) }
}

fn non_microsoft<const LEADING_DOT: bool>(mut name: &[u8]) -> Option<String> {
    let dot = LEADING_DOT && name.starts_with(b".");
    if dot {
        name = &name[1..];
    }
    let result = if name.starts_with(b"_R") {
        // LLVM demangles up to the first dot and parenthesizes the rest.
        let dot = name.iter().position(|&b| b == b'.').unwrap_or(name.len());
        let text = rust(&name[..dot])?;
        if dot == name.len() { Some(text) } else { Some(format!("{text} ({})", String::from_utf8_lossy(&name[dot..]))) }
    } else if name.starts_with(b"_D") {
        dlang::demangle(name)
    } else {
        itanium(name)
    }?;
    Some(prefixed(if dot { b"." } else { b"" }, result))
}

fn itanium(mut name: &[u8]) -> Option<String> {
    let alloc = name.starts_with(b"__alloc_token_");
    if alloc {
        name = &name[14..];
        let digits = name.iter().take_while(|b| b.is_ascii_digit()).count();
        if digits != 0 && name.get(digits) == Some(&b'_') {
            name = &name[digits + 1..];
        }
    }
    let underscores = name.iter().take_while(|&&b| b == b'_').count();
    if !(1..=4).contains(&underscores) || name.get(underscores) != Some(&b'Z') {
        return None;
    }
    let normalized = &name[underscores - 1..];
    if underscores <= 2 {
        let mut text = bald_itanium_demangle::demangle_llvm(normalized)?;
        if alloc {
            text.push_str(" (.alloc_token)");
        }
        return Some(text);
    }
    // Blocks carry an encoding and an optional decimal discriminator. LLVM
    // ignores any dot suffix after the invocation discriminator.
    let at = normalized.windows(13).position(|s| s == b"_block_invoke")?;
    let suffix = &normalized[at + 13..];
    let suffix = suffix.split(|&b| b == b'.').next()?;
    let digits = suffix.strip_prefix(b"_").unwrap_or(suffix);
    if (!suffix.is_empty() && digits.is_empty()) || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let text = bald_itanium_demangle::demangle_llvm(&normalized[..at])?;
    Some(format!("invocation function for block in {text}"))
}

//! GNU ld short-option clusters (`-sN`) and long options GNU reads as a
//! short option with a joined value.
use anyhow::{Result, bail};

/// The flags of a cluster, and where a valued option's joined tail starts.
pub type Cluster = (Vec<&'static str>, Option<usize>);

/// Expand a cluster. GNU refuses a valued letter in one ("unable to
/// disambiguate") only while warnings are on; after `-w` it takes the rest
/// of the word as that option's value: `-wefoo` is `-w -e foo`.
pub fn expand(arg: &str, silenced: bool) -> Result<Option<Cluster>> {
    match parse(arg, silenced) {
        Ok(Some((flags, tail))) => Ok(Some((spell(flags), tail))),
        Ok(None) => Ok(None),
        Err(Invalid::Unrecognized) => bail!("unrecognised option: {arg}"),
        Err(Invalid::Ambiguous) => bail!("unable to disambiguate: {arg} (did you mean -{arg} ?)"),
    }
}

enum Invalid {
    Unrecognized,
    Ambiguous,
}

fn flag(byte: u8) -> Option<&'static str> {
    Some(match byte {
        b'd' => "-d",
        b'E' => "-E",
        b'g' => "-g",
        b'i' => "-i",
        b'M' => "-M",
        b'n' => "-n",
        b'N' => "-N",
        b'q' => "-q",
        b'r' => "-r",
        b's' => "-s",
        b'S' => "-S",
        b't' => "-t",
        b'v' => "-v",
        b'V' => "-V",
        b'w' => "-w",
        b'x' => "-x",
        b'X' => "-X",
        b'(' => "-(",
        b')' => "-)",
        _ => return None,
    })
}

fn spell(letters: &[u8]) -> Vec<&'static str> {
    letters.iter().filter_map(|&byte| flag(byte)).collect()
}

type Letters<'a> = (&'a [u8], Option<usize>);

fn parse(arg: &str, silenced: bool) -> Result<Option<Letters<'_>>, Invalid> {
    let bytes = arg.as_bytes();
    if bytes.len() <= 2
        || bytes[0] != b'-'
        || flag(bytes[1]).is_none()
        || bald_args_spelling::known_gnu_long_option(arg)
    {
        return Ok(None);
    }
    let letters = &bytes[1..];
    let Some(count) = scan(letters, silenced)? else { return Ok(None) };
    let tail = if count == letters.len() { None } else { Some(count + 1) };
    Ok(Some((&letters[..count], tail)))
}

// Return the length of the leading sequence of flags. A shorter length
// identifies the first valued letter, whose suffix belongs to that letter.
fn scan(letters: &[u8], mut silenced: bool) -> Result<Option<usize>, Invalid> {
    for (index, &byte) in letters.iter().enumerate() {
        if flag(byte).is_some() {
            // GNU lexsup refuses -i and -r before the end of a cluster, which
            // would otherwise read `-rpath,a` as -r -p -a -t -h.
            if matches!(byte, b'i' | b'r') && index + 1 < letters.len() {
                return Err(Invalid::Unrecognized);
            }
            silenced |= byte == b'w';
        } else if b"aAbcefFGhIlLmOoRTuYyz".contains(&byte) {
            if silenced {
                return Ok(Some(index));
            }
            return Err(Invalid::Ambiguous);
        } else {
            return Ok(None);
        }
    }
    Ok(Some(letters.len()))
}

/// GNU checks the second option after a leading -w has already silenced it.
pub fn warn(flags: &[&str], tail: bool) -> bool {
    let Some(&first) = flags.first() else { return false };
    first != "-w" && (tail && flags.len() > 1 || flags.iter().any(|flag| *flag != first))
}

/// The parser pops short options before reading another argument. Store
/// the valued tail with its original source, then the flags in reverse.
pub fn enqueue<'arg, T>(
    shorts: &mut Vec<(Option<T>, &'arg str)>,
    mut flags: Vec<&'arg str>,
    tail: Option<T>,
    source: &'arg str,
) {
    if let Some(word) = tail {
        shorts.push((Some(word), source));
    }
    while let Some(flag) = flags.pop() {
        shorts.push((None, flag));
    }
}

/// A long option GNU ld reads with one dash as a short option and its joined
/// value, where ld.lld reads the long option: `-undefined-version` is
/// `-u ndefined-version`, `-export-dynamic-symbol=x` is the entry
/// `xport-dynamic-symbol=x` and `-library=b` is the library `ibrary=b`. No
/// link means these, so the GNU grammar refuses them; the result is the short
/// option's letter.
pub fn misread_long_option(arg: &str) -> Option<char> {
    let name = bald_args_spelling::scan::before_equals(arg.strip_prefix('-')?);
    match name {
        "export-dynamic-symbol" | "export-dynamic-symbol-list" => Some('e'),
        "library" | "library-path" => Some('l'),
        "mri-script" => Some('m'),
        "undefined-version" => Some('u'),
        "optimize-bb-jumps"
        | "opt-remarks-"
        | "opt-remarks-filename"
        | "opt-remarks-format"
        | "opt-remarks-hotness-threshold"
        | "opt-remarks-passes"
        | "opt-remarks-with-hotness" => Some('o'),
        _ => None,
    }
}

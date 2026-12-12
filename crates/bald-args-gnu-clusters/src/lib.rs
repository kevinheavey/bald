//! GNU ld short-option clusters (`-sN`) and long options GNU reads as a
//! short option with a joined value.
use anyhow::{Result, bail};

/// The flags of a cluster, and where a valued option's joined tail starts.
pub type Cluster = (Vec<&'static str>, Option<usize>);

/// Expand a cluster. GNU refuses a valued letter in one ("unable to
/// disambiguate") only while warnings are on; after `-w` it takes the rest
/// of the word as that option's value: `-wefoo` is `-w -e foo`.
pub fn expand(arg: &str, silenced: bool) -> Result<Option<Cluster>> {
    const FLAGS: &[&str] = &[
        "-d", "-E", "-g", "-i", "-M", "-n", "-N", "-q", "-r", "-s", "-S", "-t", "-v", "-V", "-w", "-x", "-X", "-(",
        "-)",
    ];
    let bytes = arg.as_bytes();
    if bytes.len() <= 2
        || bytes[0] != b'-'
        || !FLAGS.iter().any(|flag| flag.as_bytes()[1] == bytes[1])
        || bald_args_spelling::known_gnu_long_option(arg)
    {
        return Ok(None);
    }
    let mut silenced = silenced;
    let mut flags = Vec::with_capacity(bytes.len() - 1);
    for (index, &byte) in bytes.iter().enumerate().skip(1) {
        if let Some(&flag) = FLAGS.iter().find(|flag| flag.as_bytes()[1] == byte) {
            // GNU lexsup refuses -i and -r before the end of a cluster, which
            // would otherwise read `-rpath,a` as -r -p -a -t -h.
            if matches!(byte, b'i' | b'r') && index + 1 < bytes.len() {
                bail!("unrecognised option: {arg}");
            }
            silenced |= byte == b'w';
            flags.push(flag);
        } else if b"aAbcefFGhIlLmOoRTuYyz".contains(&byte) {
            if silenced {
                return Ok(Some((flags, Some(index))));
            }
            // GNU 2.42 lex sup rejects valued cluster tails as ambiguous.
            bail!("unable to disambiguate: {arg} (did you mean -{arg} ?)");
        } else {
            return Ok(None);
        }
    }
    Ok(Some((flags, None)))
}

/// A long option GNU ld reads with one dash as a short option and its joined
/// value, where ld.lld reads the long option: `-undefined-version` is
/// `-u ndefined-version`, `-export-dynamic-symbol=x` is the entry
/// `xport-dynamic-symbol=x` and `-library=b` is the library `ibrary=b`. No
/// link means these, so the GNU grammar refuses them; the result is the short
/// option's letter.
pub fn misread_long_option(arg: &str) -> Option<char> {
    let rest = arg.strip_prefix('-').filter(|rest| !rest.starts_with('-'))?;
    let name = rest.split('=').next().unwrap_or(rest);
    matches!(
        name,
        "export-dynamic-symbol"
            | "export-dynamic-symbol-list"
            | "library"
            | "library-path"
            | "mri-script"
            | "undefined-version"
    )
    .then(|| name.chars().next())
    .flatten()
}

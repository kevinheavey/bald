//! `-R` and `--just-symbols`, which name a file for its symbols. In GNU ld they can also name a directory for the loader.
use bald_args_values::fnv1a;
use std::path::Path;

pub fn r_is_just_symbols(root: Option<&Path>, path: &str, aux_hash: &mut u64) -> bool {
    let file = bald_chroot::resolve(root, path.as_ref()).is_file();
    *aux_hash = symbols_hash(*aux_hash, path, file);
    file
}

/// The names after `-R` and `--just-symbols`, with their positions. A word that is another option's value counts too.
fn named<'words, 'arg>(words: &'words [&'arg str]) -> impl Iterator<Item = (usize, &'arg str)> + use<'words, 'arg> {
    words.iter().enumerate().filter_map(|(at, word)| match *word {
        "-R" | "-just-symbols" | "--just-symbols" => Some((at, *words.get(at + 1)?)),
        _ if word.starts_with("-R") => Some((at, &word[2..])),
        _ => {
            let option = word.strip_prefix("--").or_else(|| word.strip_prefix('-'))?;
            Some((at, option.strip_prefix("just-symbols=")?))
        }
    })
}

/// The words before the first of GNU ld's options that names a file for its symbols. There these options name directories.
pub fn before_symbols<'words, 'arg>(root: Option<&Path>, words: &'words [&'arg str]) -> &'words [&'arg str] {
    let file = named(words).find(|(_, path)| bald_chroot::resolve(root, path.as_ref()).is_file());
    file.map_or(words, |(at, _)| &words[..at])
}

/// Note that these names were not files.
pub fn note_directories(words: &[&str], aux_hash: &mut u64) {
    for (_, path) in named(words) {
        *aux_hash = symbols_hash(*aux_hash, path, false);
    }
}

fn symbols_hash(hash: u64, path: &str, file: bool) -> u64 {
    hash.rotate_left(13) ^ fnv1a(path.as_bytes()) ^ u64::from(file)
}

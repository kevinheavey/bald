#![forbid(unsafe_code)]

//! What a link's objects ask for in directives, each thing once.
//!
//! Common headers put the same few directives in every object. Tens of
//! thousands of objects are read here in parallel, and each distinct one is
//! then looked at once.

use anyhow::{Result, ensure};
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use rayon::iter::ParallelIterator as _;
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::Hash;

/// The first of each item that `items` gives for `inputs`, in order, with
/// what `key` takes for the same.
pub fn firsts<'i, T: Sync, V: Send, K: Hash + Eq, I: Iterator<Item = V>>(
    par: &bald_par::Par,
    inputs: &'i [T],
    items: impl Fn(&'i T) -> I + Sync,
    key: impl Fn(&V) -> K + Sync,
) -> Vec<V> {
    let mut blocks: Vec<Vec<V>> = (par.chunks(inputs, 256))
        .map(|inputs| {
            let mut seen = FxHashSet::default();
            inputs.iter().flat_map(&items).filter(|item| seen.insert(key(item))).collect()
        })
        .collect();
    // Then those of eight blocks at once, until one is left.
    while blocks.len() > 1 {
        let mut groups = Vec::with_capacity(blocks.len().div_ceil(8));
        let mut rest = blocks.into_iter();
        while rest.len() != 0 {
            groups.push(rest.by_ref().take(8).collect::<Vec<_>>());
        }
        blocks = (par.into_iter(groups))
            .map(|group| {
                let mut seen = FxHashSet::default();
                group.into_iter().flatten().filter(|item| seen.insert(key(item))).collect()
            })
            .collect();
    }
    blocks.pop().unwrap_or_default()
}

/// The first object with each value of `option`'s directives.
fn values<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    option: DirectiveOption,
) -> Vec<(&'a CoffObject<'a>, &'a [u8])> {
    let of = |object: &'a CoffObject<'a>| object.directive_values(option).map(move |value| (object, value));
    firsts(par, objects, of, |&(_, value)| value)
}

/// [`bald_coff::alternate_names`] of many objects.
pub fn alternate_names<'a>(par: &bald_par::Par, objects: &'a [CoffObject<'a>]) -> Result<Vec<(&'a [u8], &'a [u8])>> {
    bald_coff::alternate_names_among(values(par, objects, DirectiveOption::AlternateName))
}

/// Enforce the `/FAILIFMISMATCH:key=value` directives of the live objects;
/// unextracted archive members' do not count.
pub fn validate_fail_if_mismatch(par: &bald_par::Par, objects: &[CoffObject<'_>]) -> Result<()> {
    let mut required: FxHashMap<&[u8], (&[u8], &str)> = FxHashMap::default();
    for (object, argument) in values(par, objects, DirectiveOption::FailIfMismatch) {
        let (key, value) = bald_coff::key_value(object, "/FAILIFMISMATCH", argument)?;
        // Command-line options arrive as the command-line object.
        let command_line = bald_coff_types::SyntheticObject::CommandLine.is(&object.name);
        let name = if command_line { "cmd-line" } else { &object.name };
        let (previous, source) = *required.entry(key).or_insert((value, name));
        ensure!(
            previous == value,
            "/failifmismatch: mismatch detected for '{}':\n>>> {source} has value {}\n>>> {name} has value {}",
            String::from_utf8_lossy(key),
            String::from_utf8_lossy(previous),
            String::from_utf8_lossy(value)
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn firsts_are_those_of_one_pass() {
        let inputs: Vec<u32> = (0..5_000).map(|i| i * 7919 % 4_001).collect();
        let items = |&input: &u32| [input % 97, input % 1_009, input].into_iter();
        let mut seen = FxHashSet::default();
        let expected: Vec<u32> = inputs.iter().flat_map(items).filter(|&item| seen.insert(item)).collect();
        assert_eq!(bald_test_support_par::par(|par| firsts(par, &inputs, items, |&item| item)), expected);
    }

    #[test]
    fn the_first_conflict_in_input_order_is_the_one_reported() {
        let object = |directives: &[&str]| {
            let directives: Vec<String> = directives.iter().map(ToString::to_string).collect();
            bald_pe_driver_directives::object(0x8664, &directives).unwrap()
        };
        let mut data = vec![object(&["/FAILIFMISMATCH:k=1", "/ALTERNATENAME:a=b"]); 700];
        data.push(object(&["/FAILIFMISMATCH:k=2", "/ALTERNATENAME:c=d"]));
        data.push(object(&["/FAILIFMISMATCH:k=3"]));
        let objects: Vec<_> =
            data.iter().enumerate().map(|(i, data)| CoffObject::parse(format!("{i}.obj"), data).unwrap()).collect();
        bald_test_support_par::par(|par| {
            let error = validate_fail_if_mismatch(par, &objects).unwrap_err().to_string();
            assert!(error.contains("0.obj has value 1") && error.contains("700.obj has value 2"), "{error}");
            assert!(validate_fail_if_mismatch(par, &objects[..700]).is_ok());
            assert_eq!(alternate_names(par, &objects).unwrap(), [(&b"a"[..], &b"b"[..]), (b"c", b"d")]);
        });
    }
}

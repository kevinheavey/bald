use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_merge::merge;

fn library(names: &[&str], own: usize, weak: &[&str], tls: &[&str]) -> MachoDylib {
    let bytes = |names: &[&str]| names.iter().map(|name| name.as_bytes().to_vec()).collect();
    MachoDylib {
        install_name: "/same".into(),
        exports: bytes(names),
        own_exports: own,
        weak_exports: bytes(weak),
        thread_local_exports: bytes(tls),
        ..Default::default()
    }
}

#[test]
fn coalescing_preserves_own_priority_and_strong_target_metadata() {
    let mut first = library(&["own", "weak", "promoted", "tail"], 2, &["weak"], &["weak"]);
    merge(&mut first, library(&["weak", "promoted", "new", "tail2"], 3, &[], &["new"]));
    assert_eq!(first.exports, ["own", "weak", "promoted", "new", "tail", "tail2"].map(|s| s.as_bytes().to_vec()));
    assert_eq!(first.own_exports, 4);
    assert!(first.weak_exports.is_empty());
    assert_eq!(first.thread_local_exports, [b"new".to_vec()]);
    merge(&mut first, library(&["own", "newweak"], 2, &["own", "newweak"], &["own"]));
    assert_eq!(first.weak_exports, [b"newweak".to_vec()]);
    assert_eq!(first.thread_local_exports, [b"new".to_vec()]);
    assert_eq!(first.own_exports, 5);
}

/// A library merged with an identical copy keeps its lists, with or
/// without the shortcut that skips building the sets.
#[test]
fn merging_a_copy_changes_nothing_but_warnings() {
    for (names, own, tls) in
        [(&["a", "b", "b", "c"][..], 2, &["c"][..]), (&["a", "b"][..], 9, &[][..]), (&[][..], 0, &[][..])]
    {
        let mut first = library(names, own, &[], tls);
        let mut copy = library(names, own, &[], &[]);
        copy.warnings.push("warned".into());
        copy.app_extension_unsafe = true;
        merge(&mut first, copy);
        assert_eq!(first.exports, library(names, own, &[], tls).exports);
        assert_eq!(first.own_exports, own.min(names.len()));
        assert_eq!(first.thread_local_exports, library(names, own, &[], tls).thread_local_exports);
        assert_eq!(first.warnings, ["warned"]);
        assert!(first.app_extension_unsafe);
    }
}

/// Weak names that both copies export stay weak only if the first copy still
/// has them weak, in the second copy's order and as often as it lists them.
#[test]
fn many_weak_exports_merge_as_a_search_of_the_list_would() {
    let names: Vec<String> = (0..60_000).map(|i| format!("_w{i}")).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    // The first copy has every third name strong; the second makes every
    // fifth strong and lists one weak name twice.
    let first_weak: Vec<&str> = names.iter().copied().enumerate().filter(|(i, _)| i % 3 != 0).map(|(_, n)| n).collect();
    let mut second_weak: Vec<&str> =
        names.iter().copied().enumerate().rev().filter(|(i, _)| i % 5 != 0).map(|(_, n)| n).collect();
    second_weak.push(names[1]);
    let mut first = library(&names, names.len(), &first_weak, &[]);
    merge(&mut first, library(&names, names.len(), &second_weak, &[]));
    let index = |name: &&str| name[2..].parse::<usize>().unwrap();
    let kept = first_weak.iter().filter(|name| index(name) % 5 != 0);
    let added = second_weak.iter().filter(|name| index(name) % 3 != 0);
    let expected: Vec<Vec<u8>> = kept.chain(added).map(|name| name.as_bytes().to_vec()).collect();
    assert_eq!(first.weak_exports, expected);
    assert_eq!(first.exports.len(), names.len());
}

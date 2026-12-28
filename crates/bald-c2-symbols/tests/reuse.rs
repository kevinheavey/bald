use anyhow::Result;
use bald_c2_inputs::resolver::{Originals, Resolver};
use bald_c2_inputs::{Graph, Inputs};
use bald_c2_symbols::reuse::Fingerprint;
use std::path::Path;

struct Driver(Vec<u8>, Vec<u8>);
impl Resolver for Driver {
    fn originals(&self) -> Option<Originals<'_>> {
        None
    }
    fn stage_companion(&mut self, _: &Path) -> Result<()> {
        unreachable!()
    }
    fn libraries(&mut self, request: &[u8]) -> Result<Vec<u8>> {
        assert!(self.0.is_empty());
        assert_eq!(request.len(), 17);
        assert_eq!(request[0], b'K');
        self.0.extend_from_slice(request);
        Ok(std::mem::take(&mut self.1))
    }
}

const VERSION: [u16; 4] = [19, 44, 35230, 0];

fn manifest(flags: u8) -> Vec<u8> {
    let mut bytes = b"BC26\x64\x86\0".to_vec();
    bytes.extend([flags, b'G', 1]);
    for n in [1u32, 2, 3] {
        bytes.extend(n.to_le_bytes());
    }
    bytes.push(b'!');
    bytes
}

fn key(flags: u8, version: [u16; 4], payload: &[u8], server: bool, edit: &str) -> Vec<u8> {
    let mut bytes = manifest(flags);
    if let Some(profile) = edit.strip_prefix("profile:") {
        bytes.splice(8..8, format!("Q{profile}\0").bytes());
    }
    if edit == "status" {
        bald_c2_inputs::Mode::Status.apply(&mut bytes).unwrap();
    }
    let inputs = Inputs::parse(&bytes).unwrap();
    let mut graph = Graph::new(&inputs, false).unwrap();
    let mut hash = Fingerprint::start(&inputs, version, Path::new("c2.dll"), &bytes);
    hash.module(&inputs.units[0], payload, server).unwrap();
    hash.library(b"Lrequest", if edit == "response" { b"changed" } else { b"original" });
    if edit == "visibility" {
        graph.external.insert(b"helper".as_slice().into());
    }
    graph.throwing_new = edit == "throw";
    let selection = if edit == "override" { b"override".as_slice() } else { &[] };
    let mut driver = Driver(Vec::new(), vec![0]);
    assert!(!hash.lookup(&mut driver, &graph, edit != "gc", selection).unwrap());
    driver.0
}

#[test]
fn ordinary_full_links_and_unknown_type_servers_do_not_offer_a_replay_key() {
    for (flags, server) in [(0, false), (32, false), (2, true), (64, false), (34, true)] {
        assert!(key(flags, VERSION, b"xxabc", server, "").is_empty());
    }
}

#[test]
fn track_live_ir_toolset_and_native_selection_independently() {
    let original = key(34, VERSION, b"xxabcYY", false, "");
    assert_eq!(original.len(), 17);
    assert_eq!(original, key(34, VERSION, b"xxabc", false, "status"));
    // Adjacent archive members are irrelevant.
    assert_eq!(original, key(34, VERSION, b"00abc11", false, ""));
    assert_ne!(original, key(34, VERSION, b"xxadcYY", false, ""));
    assert_ne!(original, key(34, [19, 44, 35230, 1], b"xxabc", false, ""));
    assert_ne!(original, key(35, VERSION, b"xxabc", false, ""));
    for option in ["response", "visibility", "throw", "override", "gc"] {
        assert_ne!(original, key(34, VERSION, b"xxabc", false, option), "{option}");
    }
}

#[test]
fn invalid_member_ranges_never_get_a_cache_hit() {
    let bytes = manifest(34);
    let inputs = Inputs::parse(&bytes).unwrap();
    let mut hash = Fingerprint::start(&inputs, VERSION, Path::new("c2.dll"), &bytes);
    assert!(hash.module(&inputs.units[0], b"xxab", false).is_err());
}

#[test]
fn require_an_explicit_hit_from_the_driver() {
    let bytes = manifest(34);
    let inputs = Inputs::parse(&bytes).unwrap();
    let graph = Graph::new(&inputs, false).unwrap();
    let lookup = |reply| {
        let mut hash = Fingerprint::start(&inputs, VERSION, Path::new("c2.dll"), &bytes);
        hash.module(&inputs.units[0], b"xxabc", false).unwrap();
        hash.lookup(&mut Driver(Vec::new(), reply), &graph, true, b"selected")
    };
    assert!(lookup(vec![1]).unwrap());
    assert!(!lookup(vec![0]).unwrap());
    for invalid in [vec![], vec![2], vec![1, 0]] {
        assert!(lookup(invalid).is_err());
    }
}

#[test]
fn profile_use_tracks_mode_database_and_ir_but_training_never_replays() {
    let profile = |name| key(32, VERSION, b"xxabc", false, name);
    let initial = profile("profile:oapp.pgd");
    assert_eq!(initial.len(), 17);
    for mode in ["profile:aapp.pgd", "profile:uapp.pgd", "profile:oother.pgd"] {
        let changed = profile(mode);
        assert_eq!(changed.len(), 17);
        assert_ne!(initial, changed);
    }
    assert_ne!(initial, key(32, VERSION, b"xxabd", false, "profile:oapp.pgd"));
    assert!(profile("profile:iapp.pgd").is_empty());
    assert!(profile("profile:fapp.pgd").is_empty());
    assert!(key(32, VERSION, b"xxabc", true, "profile:oapp.pgd").is_empty());
    for flags in [0, 64] {
        let debug = key(flags, VERSION, b"xxabc", false, "profile:oapp.pgd");
        assert_eq!(debug.len(), 17);
        assert_ne!(debug, initial);
    }
}

#[test]
fn incremental_debug_and_release_selections_do_not_alias() {
    let debug = key(2, VERSION, b"xxabc", false, "");
    assert_eq!(debug.len(), 17);
    assert_ne!(debug, key(34, VERSION, b"xxabc", false, ""));
    assert_ne!(debug, key(2, VERSION, b"xxabd", false, ""));
}

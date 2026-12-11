#![cfg(all(kani, unix))]

use bald_llvm_lto_types::index_only::IndexOnly;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[kani::proof]
#[kani::unwind(6)]
fn an_index_request_retains_only_the_last_joined_list_operand() {
    let old_bytes: [u8; 4] = kani::any();
    let new_bytes: [u8; 4] = kani::any();
    let old_len: usize = kani::any();
    let new_len: usize = kani::any();
    kani::assume(old_len <= old_bytes.len() && new_len <= new_bytes.len());
    let prior = &old_bytes[..old_len];
    let next = &new_bytes[..new_len];
    let prior_enabled: bool = kani::any();
    let joined: bool = kani::any();
    let mut mode = IndexOnly::default();
    if prior_enabled {
        mode.request(Some(Path::new(OsStr::from_bytes(prior))));
    }
    assert_eq!(mode.enabled(), prior_enabled);
    let old_list = (prior_enabled && !prior.is_empty()).then_some(prior);
    assert_eq!(mode.list().map(|p| p.as_os_str().as_bytes()), old_list);

    mode.request(joined.then_some(Path::new(OsStr::from_bytes(next))));
    assert!(mode.enabled());
    let expected = if joined { (!next.is_empty()).then_some(next) } else { old_list };
    assert_eq!(mode.list().map(|p| p.as_os_str().as_bytes()), expected);
    kani::cover!(old_list.is_some() && !joined, "bare request retains an earlier list");
    kani::cover!(old_list.is_some() && joined && next.is_empty(), "joined empty request clears an earlier list");
    kani::cover!(old_list.is_some() && joined && !next.is_empty() && next != prior, "joined name replaces the list");
}

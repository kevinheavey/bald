#![cfg(unix)]
use bald_memory_advice::reservation::{ARENA_ALIGNMENT, Reservation};

#[test]
fn trimming_retains_exactly_the_aligned_arena() {
    for pages in [1, 3, 16] {
        let size = pages * ARENA_ALIGNMENT;
        let region = Reservation::anonymous(size + ARENA_ALIGNMENT).unwrap();
        let expected = region.address().addr().next_multiple_of(ARENA_ALIGNMENT);
        let trimmed = region.trim_for_arena().unwrap();
        assert_eq!(trimmed.address().addr(), expected);
        assert_eq!(trimmed.size(), size);
    }
}

#[test]
fn trimming_requires_a_whole_arena_and_one_page_of_slack() {
    for size in [4096, ARENA_ALIGNMENT, ARENA_ALIGNMENT * 2 - 4096] {
        let region = Reservation::anonymous(size).unwrap();
        assert!(region.trim_for_arena().is_none());
    }
}

#[test]
fn writable_reservation_keeps_its_size_and_rejects_empty_mappings() {
    assert!(Reservation::anonymous_noreserve(0).is_none());
    let size = 3 * ARENA_ALIGNMENT;
    let region = Reservation::anonymous_noreserve(size).unwrap();
    assert_eq!(region.size(), size);
    assert!(!region.address().is_null());
}

/// The child has a limit, and finds that its own mappings use part of it.
#[cfg(target_os = "linux")]
#[test]
fn address_space_left_counts_what_is_mapped() {
    use bald_memory_advice::limit::address_space_left;
    use nix::sys::resource::{RLIM_INFINITY, Resource, getrlimit, setrlimit};
    const CHILD: &str = "BALD_ADDRESS_SPACE_LEFT_TEST";
    const MAPPED: usize = 256 << 20;
    if std::env::var_os(CHILD).is_none() {
        if getrlimit(Resource::RLIMIT_AS).unwrap().0 == RLIM_INFINITY {
            assert_eq!(address_space_left(), None);
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "address_space_left_counts_what_is_mapped", "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        return;
    }
    let limit = 4 << 30;
    setrlimit(Resource::RLIMIT_AS, limit, limit).unwrap();
    let before = address_space_left().unwrap();
    assert!(before < limit);
    let region = Reservation::anonymous_noreserve(MAPPED).unwrap();
    // Other threads of the test can map a little too.
    let used = before - address_space_left().unwrap();
    assert!((MAPPED as u64..MAPPED as u64 + (16 << 20)).contains(&used), "{used}");
    drop(region);
}

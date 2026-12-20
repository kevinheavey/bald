use super::{admit, checked_tail};

#[test]
fn reset_requires_the_whole_fresh_reserve() {
    let mut tail = vec![0; 65536 + 8];
    let mut old = tail.clone();
    old[0] = 9;
    old[1] = 8;
    assert!(checked_tail(8, &tail, None));
    assert!(checked_tail(8, &tail, Some(&old)));
    assert!(!checked_tail(0, &tail, None));
    assert!(!checked_tail(16, &tail, Some(&old)));
    tail[1] = 8;
    assert!(!checked_tail(8, &tail, Some(&old)));
    tail[0] = 9;
    assert!(checked_tail(0, &tail, Some(&old)));
    assert!(!checked_tail(8, &tail, None));
    assert!(!admit(u64::MAX, 65535, false, true));
}

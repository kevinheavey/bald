use bald_execution::{HelperSlot, parallelism};
use bald_jobserver_unix::Slots;

fn main() {
    let mut args = std::env::args().skip(1);
    let first = args.next().as_deref() == Some("build");
    let count: usize = args.next().unwrap().parse().unwrap();
    let Some(slots) = Slots::join_build(first) else {
        println!("unavailable");
        return;
    };
    assert_eq!(slots.held(), 0);
    assert_eq!(parallelism(), if first { count + 1 } else { usize::MAX });
    let mut main = HelperSlot::new(0);
    assert!(main.acquire());
    let mut extra = Vec::new();
    for i in 1..=count {
        let mut next = HelperSlot::new(i);
        let mut attempts = 0;
        while !next.acquire() {
            attempts += 1;
            assert!(attempts < 1000);
        }
        // A repeated request by a current holder takes no additional token.
        assert!(next.acquire());
        extra.push(next);
    }
    assert_eq!(slots.held(), count);
    let mut last = HelperSlot::new(count + 1);
    assert!(!last.acquire());
    for mut slot in extra {
        slot.release();
        slot.release();
    }
    drop(slots);
    // The capacity callback holds a weak reference. Once the slot owner
    // has gone, it must observe shutdown even though the gate is global.
    assert_eq!(parallelism(), 1);
    assert!(last.acquire());
    println!("returned {}", count);
}

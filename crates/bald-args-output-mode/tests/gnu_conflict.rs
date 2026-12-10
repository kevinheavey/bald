#![cfg(kani)]

use bald_args_elf::OutputKind;
use bald_args_output_mode::OutputMode;

#[kani::proof]
fn gnu_relocatable_conflicts_identify_the_active_mode_and_preserve_state() {
    use OutputKind::{Executable, Pie, Relocatable, Shared};
    let mut mode = OutputMode::arbitrary_elf(false);
    let before = mode.resolve(false).unwrap();
    let was_shared = mode.saw_shared();
    let next = [Executable, Pie, Shared, Relocatable][usize::from(kani::any::<u8>() & 3)];
    let expected = match (before, next) {
        (Relocatable, Shared) | (Shared, Relocatable) => Some("-r and -shared may not be used together"),
        (Relocatable, Pie) | (Pie, Relocatable) => Some("-r and -pie may not be used together"),
        _ => None,
    };
    let observed = mode.select(next, false).err();
    assert_eq!(observed.is_some(), expected.is_some());
    if let (Some(message), Some(expected)) = (observed, expected) {
        assert_eq!(message.len(), expected.len());
        let index: usize = kani::any();
        if index < expected.len() {
            assert_eq!(message.as_bytes()[index], expected.as_bytes()[index]);
        }
        assert_eq!(mode.resolve(false), Ok(before));
        assert_eq!(mode.saw_shared(), was_shared);
    } else {
        assert_eq!(mode.resolve(false), Ok(next));
        assert_eq!(mode.saw_shared(), was_shared || next == Shared);
    }
    kani::cover!(
        before == Pie && was_shared && next == Relocatable,
        "a superseded shared request precedes the conflict"
    );
    kani::cover!(before == Shared && next == Relocatable, "the active shared request conflicts");
}

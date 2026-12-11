#![cfg(kani)]

use bald_args_common::{Input, InputKind};
use bald_args_state::{InputScope, InputState, SavedInputState};

const MAX_FRAMES: usize = 1 << 20;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, kani::Arbitrary)]
struct Flags {
    static_search: bool,
    as_needed: bool,
    whole_archive: bool,
    copy_needed: bool,
}

impl Flags {
    fn select(self, input: &mut InputState<'_>, stack: &mut Vec<SavedInputState>) {
        input.link_static = self.static_search;
        input.copy_needed = self.copy_needed;
        let mut scope = InputScope::new(input, stack);
        if self.as_needed {
            scope.set_as_needed::<true>();
        } else {
            scope.set_as_needed::<false>();
        }
        if self.whole_archive {
            scope.set_whole_archive::<true>();
        } else {
            scope.set_whole_archive::<false>();
        }
    }

    fn check(self, operand: &Input<'_>) {
        assert_eq!(operand.link_static, self.static_search);
        assert_eq!(operand.as_needed, self.as_needed);
        assert_eq!(operand.whole_archive, self.whole_archive);
        assert_eq!(operand.copy_needed, self.copy_needed);
    }
}

fn check_live(input: &InputState<'_>, flags: Flags) {
    let direct = kani::any();
    let kind = InputKind::File("probe.o".into());
    let operand = if direct { input.input::<true>(kind) } else { input.input::<false>(kind) };
    flags.check(&operand);
    assert_eq!(operand.direct, direct);
    assert_eq!(operand.binary, input.binary_format);
    assert_eq!(operand.lazy, input.groups.lazy());
    let group = input.groups.operand_group();
    assert_eq!(operand.group, group);
}

#[kani::proof]
fn input_scope_empty() {
    let mut input = InputState::default();
    let mut stack = Vec::with_capacity(kani::any_where(|&n| n <= MAX_FRAMES));
    check_live(&input, Flags::default());
    let prior: Flags = kani::any();
    prior.select(&mut input, &mut stack);
    assert!(!InputScope::new(&mut input, &mut stack).pop_state());
    assert!(stack.is_empty());
    check_live(&input, prior);
    InputScope::new(&mut input, &mut stack).push_state();
    assert_eq!(stack.len(), 1);
    let inner: Flags = kani::any();
    inner.select(&mut input, &mut stack);
    assert!(InputScope::new(&mut input, &mut stack).pop_state());
    assert!(stack.is_empty());
    check_live(&input, prior);
}

#[kani::proof]
#[kani::unwind(48)]
fn input_scope_nested() {
    let mut input = InputState::default();
    let mut stack = Vec::new();
    let outside: Flags = kani::any();
    let middle: Flags = kani::any();
    let inside: Flags = kani::any();

    outside.select(&mut input, &mut stack);
    input.push_file("first.o");
    InputScope::new(&mut input, &mut stack).push_state();
    assert_eq!(stack.len(), 1);
    check_live(&input, outside);
    middle.select(&mut input, &mut stack);
    input.push(InputKind::Lib("middle".into()));
    InputScope::new(&mut input, &mut stack).push_state();
    assert_eq!(stack.len(), 2);
    check_live(&input, middle);
    inside.select(&mut input, &mut stack);
    input.push_file("third.o");
    check_live(&input, inside);

    // Format and grouping belong to other parts of the command line. Even an
    // arbitrary change after both pushes must survive both pops.
    let binary = kani::any();
    input.binary_format = binary;
    input.groups = kani::any();
    let before = (input.group(), input.groups.lazy(), input.groups.operand_group(), input.groups.lld_error());
    for (expected, remaining) in [(middle, 1), (outside, 0)] {
        assert!(InputScope::new(&mut input, &mut stack).pop_state());
        assert_eq!(stack.len(), remaining);
        assert_eq!(input.binary_format, binary);
        assert_eq!(
            (input.group(), input.groups.lazy(), input.groups.operand_group(), input.groups.lld_error()),
            before
        );
        check_live(&input, expected);
    }
    assert_eq!(input.inputs.len(), 3);
    outside.check(&input.inputs[0]);
    middle.check(&input.inputs[1]);
    inside.check(&input.inputs[2]);
}

// A symbolic index witnesses preservation of every frame below the top.
// Symbolic capacity and depth cover pushes with and without reallocation.
#[kani::proof]
fn input_scope_stack_step() {
    let mut stack = kani::arbitrary::any_vec_unbounded::<SavedInputState>();
    let capacity = stack.len();
    // Bound backing capacity in frames so the solver can model Vec reallocation.
    kani::assume(capacity > 0 && capacity <= MAX_FRAMES);
    let depth = kani::any_where(|&n| n > 0 && n <= capacity);
    stack.truncate(depth);
    let top = depth - 1;
    let witness: usize = kani::any_where(|&i| i <= top);
    let mut input = InputState::default();
    let saved: Flags = kani::any();
    let live: Flags = kani::any();
    let mut sample = Vec::new();
    saved.select(&mut input, &mut sample);
    InputScope::new(&mut input, &mut sample).push_state();
    stack[top] = sample[0];
    let older: Flags = kani::any();
    older.select(&mut input, &mut sample);
    InputScope::new(&mut input, &mut sample).push_state();
    if witness < top {
        stack[witness] = sample[1];
    }
    let original = if witness == top { sample[0] } else { sample[1] };
    if kani::any() {
        live.select(&mut input, &mut stack);
        assert!(InputScope::new(&mut input, &mut stack).pop_state());
        assert_eq!(stack.len(), top);
        check_live(&input, saved);
        if witness < top {
            assert!(stack[witness] == original);
        }
        kani::cover!(depth == 1024 && capacity == 1030 && witness < top, "deep pop and spare capacity");
    } else {
        // The saved frame is opaque; compare to the representation captured
        // for these same flags at depth zero, exercised by the nested harness.
        live.select(&mut input, &mut sample);
        InputScope::new(&mut input, &mut sample).push_state();
        InputScope::new(&mut input, &mut stack).push_state();
        assert_eq!(stack.len(), depth + 1);
        assert!(stack[depth] == sample[2]);
        assert!(stack[witness] == original);
        check_live(&input, live);
        kani::cover!(depth == 1024 && capacity == depth && witness < top, "deep growing push");
    }
}

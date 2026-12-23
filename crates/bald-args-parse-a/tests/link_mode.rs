#![cfg(kani)]

mod support;

use bald_args_common::{InputKind, finish_library_search};
use bald_args_elf::OutputKind;
use bald_args_output_mode::OutputMode;
use bald_args_state::ParseState;
use bald_args_state::scope::ScopeOption;
use support::dispatch;

#[derive(Clone, Copy, Debug, PartialEq, kani::Arbitrary)]
enum Switch {
    Partial,
    Shared,
    Pie,
    Executable,
    Static,
    Archive,
    Dynamic,
}

impl Switch {
    fn apply(self, s: &mut ParseState<'_>) -> Result<bool, &'static str> {
        match self {
            Self::Partial => dispatch(s, "-r"),
            Self::Shared => dispatch(s, "-shared"),
            Self::Pie => dispatch(s, "-pie"),
            Self::Executable => dispatch(s, "-no-pie"),
            Self::Static => dispatch(s, "-static"),
            Self::Archive => dispatch(s, "-Bstatic"),
            Self::Dynamic => dispatch(s, "-Bdynamic"),
        }
    }
}

fn output(s: &ParseState<'_>) -> Result<OutputKind, &'static str> {
    s.common.mode.resolve(false)
}

#[kani::proof]
fn link_mode_defaults() {
    let mut s = ParseState::default();
    s.set_lld(kani::any(), Vec::new());
    assert!(
        !s.common.mode.shared() && !s.common.mode.pie() && !s.common.mode.relocatable() && !s.common.mode.saw_shared()
    );
    assert!(!s.input.link_static && !s.elf_layout.static_mode);
    assert!(output(&s) == Ok(OutputKind::Executable));
}

#[kani::proof]
// The exact conflict messages compared below are longer than 32 bytes.
#[kani::unwind(64)]
fn link_mode_transition() {
    use Switch::{Archive, Dynamic, Executable, Partial, Pie, Shared, Static};
    // The transition borrows parser state. Its unrelated backends' destructors
    // are outside this proof, as is growth of the input vector (one witness).
    let mut s = std::mem::ManuallyDrop::new(ParseState::default());
    let (lld, archive, leading): (bool, bool, bool) = kani::any();
    let before = OutputMode::arbitrary_elf(lld);
    s.common.mode = before;
    let (shared, pie, partial, saw_shared) = (before.shared(), before.pie(), before.relocatable(), before.saw_shared());
    assert!(lld || u8::from(shared) + u8::from(pie) + u8::from(partial) <= 1);
    assert!(if lld { saw_shared == shared } else { !shared || saw_shared });
    s.input.link_static = archive;
    s.elf_layout.static_mode = leading;
    let earlier_operand: bool = kani::any();
    let prior_search: bool = kani::any();
    s.input.inputs = Vec::with_capacity(1);
    if earlier_operand {
        s.input.link_static = prior_search;
        s.input.push(InputKind::Lib(String::new()));
        s.input.link_static = archive;
    }
    let flag: Switch = kani::any();
    let ok = flag.apply(&mut s);
    let gnu_conflict = (flag == Partial && (shared || pie)) || (partial && matches!(flag, Shared | Pie));
    assert_eq!(ok.is_err(), !lld && gnu_conflict);
    if ok.is_err() {
        assert_eq!(
            (s.common.mode.shared(), s.common.mode.pie(), s.common.mode.relocatable(), s.common.mode.saw_shared()),
            (shared, pie, partial, saw_shared)
        );
        assert_eq!(s.input.link_static, archive);
        return;
    }
    assert!(ok == Ok(true));
    let (next_shared, next_pie, next_partial) = match (lld, flag) {
        (true, Shared) => (true, pie, partial),
        (true, Partial) => (shared, pie, true),
        (true, Pie | Executable) => (shared, flag == Pie, partial),
        (false, Shared | Partial | Pie | Executable) => (flag == Shared, flag == Pie, flag == Partial),
        (_, Static | Archive | Dynamic) => (shared, pie, partial),
    };
    assert_eq!(
        (s.common.mode.shared(), s.common.mode.pie(), s.common.mode.relocatable()),
        (next_shared, next_pie, next_partial)
    );
    assert_eq!(s.common.mode.saw_shared(), saw_shared || flag == Shared);
    let kind = if u8::from(next_shared) + u8::from(next_pie) + u8::from(next_partial) > 1 {
        None
    } else if next_shared {
        Some(OutputKind::Shared)
    } else if next_pie {
        Some(OutputKind::Pie)
    } else if next_partial {
        Some(OutputKind::Relocatable)
    } else {
        Some(OutputKind::Executable)
    };
    let expected = kind.ok_or(if lld && next_shared && next_pie {
        "-shared and -pie may not be used together"
    } else {
        "-r cannot be combined with -shared or -pie"
    });
    assert_eq!(output(&s), expected);
    kani::cover!(
        lld && shared && pie && !partial && flag == Executable && expected == Ok(OutputKind::Shared),
        "LLD clears a pending PIE conflict"
    );
    kani::cover!(
        !lld && shared && flag == Executable && s.common.mode.saw_shared(),
        "GNU remembers a superseded shared output"
    );
    let next_archive = match flag {
        Static | Archive => true,
        Dynamic => false,
        Partial if !lld => true,
        _ => archive,
    };
    assert_eq!(s.input.link_static, next_archive);
    if !lld {
        assert_eq!(s.elf_layout.static_mode, leading || (!earlier_operand && matches!(flag, Static | Archive)));
    }
    let mut current = [s.input.input::<false>(InputKind::Lib(String::new()))];
    let partial_output = s.common.mode.relocatable();
    finish_library_search(&mut current, partial_output);
    assert!(current[0].link_static == (next_partial || next_archive));
    if earlier_operand {
        finish_library_search(&mut s.input.inputs, partial_output);
        assert!(s.input.inputs[0].link_static == (next_partial || prior_search));
    }
}

// Scope restoration affects future operands; neither the global mode nor a
// library captured inside the frame is rolled back by the pop.
#[kani::proof]
#[kani::unwind(32)]
fn scoped_partial_library_search() {
    let mut storage = std::mem::ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let (lld, outside, cancel, reset_search): (bool, bool, bool, bool) = kani::any();
    s.common.mode = OutputMode::new(lld);
    s.input.link_static = outside;
    s.input.change_scope(&mut s.input_stack, ScopeOption::Push).unwrap();
    assert!(dispatch(s, "-r") == Ok(true));
    if cancel {
        assert!(dispatch(s, "-no-pie") == Ok(true));
    }
    if reset_search {
        assert!(dispatch(s, "-Bdynamic") == Ok(true));
    }
    let inner = s.input.input::<false>(InputKind::Lib(String::new()));
    assert!(s.input.change_scope(&mut s.input_stack, ScopeOption::Pop).is_ok());
    let mut libs = [inner, s.input.input::<false>(InputKind::Lib(String::new()))];
    finish_library_search(&mut libs, s.common.mode.relocatable());
    let partial = lld || !cancel;
    assert!(s.common.mode.relocatable() == partial);
    assert!(libs[0].link_static == (partial || !reset_search));
    assert!(libs[1].link_static == (partial || outside));
}

#[kani::proof]
#[kani::unwind(64)]
fn format_output_transitions() {
    let lld: bool = kani::any();
    let before = OutputMode::arbitrary_elf(lld);
    let (shared, pie, partial, history) = (before.shared(), before.pie(), before.relocatable(), before.saw_shared());
    let mut gold = before;
    gold.clear_pie();
    assert_eq!((gold.shared(), gold.pie(), gold.relocatable(), gold.saw_shared()), (shared, false, partial, history));
    if !lld {
        let mut raw = before;
        raw.suppress_dynamic();
        assert_eq!((raw.shared(), raw.pie(), raw.relocatable(), raw.saw_shared()), (false, false, partial, history));
    }

    let mut platform = before;
    let make_shared = kani::any();
    let macho: bool = kani::any();
    if macho {
        platform.set_macho_output(make_shared);
    } else if make_shared {
        platform.set_platform_shared::<true>();
    } else {
        platform.set_platform_shared::<false>();
    }
    let remains_partial = partial && !macho;
    assert_eq!((platform.lld(), platform.saw_shared(), platform.pie()), (lld, history, pie));
    assert_eq!((platform.shared(), platform.relocatable()), (make_shared, remains_partial));
    let expected = if lld && !macho && make_shared && pie {
        Err("-shared and -pie may not be used together")
    } else if remains_partial && (make_shared || pie) {
        Err("-r cannot be combined with -shared or -pie")
    } else if remains_partial {
        Ok(OutputKind::Relocatable)
    } else if make_shared {
        Ok(OutputKind::Shared)
    } else if pie {
        Ok(OutputKind::Pie)
    } else {
        Ok(OutputKind::Executable)
    };
    assert_eq!(platform.resolve(macho), expected);
    kani::cover!(
        macho && make_shared && pie && !history && expected == Ok(OutputKind::Shared),
        "Mach-O dylib with PIE preserves absent ELF shared history"
    );
}

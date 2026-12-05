#![cfg(kani)]

use bald_args_common::{InputKind, finish_library_search};
use bald_args_elf::OutputKind;
use bald_args_parse_a::{State, link_mode::apply};
use bald_args_state::{InputScope, ParseState};

fn dispatch(s: &mut ParseState<'_>, flag: &str) -> Result<bool, &'static str> {
    apply(
        &mut State {
            input: &mut s.input,
            formats: &mut s.script.input_format_events,
            common: &mut s.common,
            elf_layout: &mut s.elf_layout,
            elf_link: &mut s.elf_link,
            elf_dynamic: &mut s.elf_dynamic,
            diagnostics: &mut s.diagnostics,
            macho: &mut s.macho,
            pe_gnu: false,
        },
        flag,
    )
}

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
    OutputKind::resolve_for_driver(s.common.shared, s.elf_layout.pie, s.common.relocatable, s.common.lld)
}

#[kani::proof]
fn link_mode_defaults() {
    let mut s = ParseState::default();
    s.set_lld(kani::any(), Vec::new());
    assert!(!s.common.shared && !s.elf_layout.pie && !s.common.relocatable && !s.common.shared_seen);
    assert!(!s.input.link_static && !s.elf_layout.static_mode);
    assert!(output(&s) == Ok(OutputKind::Executable));
}

#[kani::proof]
#[kani::unwind(32)]
fn link_mode_transition() {
    use Switch::{Archive, Dynamic, Executable, Partial, Pie, Shared, Static};
    // The transition borrows parser state. Its unrelated backends' destructors
    // are outside this proof, as is growth of the input vector (one witness).
    let mut s = std::mem::ManuallyDrop::new(ParseState::default());
    let (lld, shared, pie, partial, archive, leading, saw_shared): (bool, bool, bool, bool, bool, bool, bool) =
        kani::any();
    // GNU has one output type; LLD has three independent requests and checks conflicts at the end.
    kani::assume(lld || u8::from(shared) + u8::from(pie) + u8::from(partial) <= 1);
    kani::assume(if lld { saw_shared == shared } else { !shared || saw_shared });
    s.common.lld = lld;
    s.common.shared = shared;
    s.common.shared_seen = saw_shared;
    s.common.relocatable = partial;
    s.elf_layout.pie = pie;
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
    assert_eq!((s.common.shared, s.elf_layout.pie, s.common.relocatable), (next_shared, next_pie, next_partial));
    assert_eq!(s.common.shared_seen, saw_shared || flag == Shared);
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
    assert_eq!(output(&s).ok(), kind);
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
    let mut current = [s.input.input(InputKind::Lib(String::new()), false)];
    let partial_output = s.common.relocatable;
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
    s.common.lld = lld;
    s.input.link_static = outside;
    InputScope::new(&mut s.input, &mut s.input_stack).push_state();
    assert!(dispatch(s, "-r") == Ok(true));
    if cancel {
        assert!(dispatch(s, "-no-pie") == Ok(true));
    }
    if reset_search {
        assert!(dispatch(s, "-Bdynamic") == Ok(true));
    }
    let inner = s.input.input(InputKind::Lib(String::new()), false);
    assert!(InputScope::new(&mut s.input, &mut s.input_stack).pop_state());
    let mut libs = [inner, s.input.input(InputKind::Lib(String::new()), false)];
    finish_library_search(&mut libs, s.common.relocatable);
    let partial = lld || !cancel;
    assert!(s.common.relocatable == partial);
    assert!(libs[0].link_static == (partial || !reset_search));
    assert!(libs[1].link_static == (partial || outside));
}

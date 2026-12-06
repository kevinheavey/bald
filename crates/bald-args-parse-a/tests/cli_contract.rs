#![cfg(kani)]

mod support;

use bald_args_common::{InputKind, finish_library_search};
use bald_args_diagnostics::{Diagnostics, warnings_block_output};
use bald_args_elf::{OutputKind, UndefAction, Unresolved};
use bald_args_parse_a::unresolved_action;
use bald_args_state::{InputScope, ParseState};
use std::mem::ManuallyDrop;

#[derive(Clone, Copy, PartialEq, Debug, kani::Arbitrary)]
enum Token {
    Partial,
    Shared,
    Pie,
    Executable,
    Static,
    Archive,
    Dynamic,
    ReportAll,
    IgnoreAll,
    IgnoreObjects,
    IgnoreLibraries,
    Defs,
    Undefs,
    AllowLibrary,
    DisallowLibrary,
    Warn,
    Error,
    Keep,
    Fatal,
    Nonfatal,
    Quiet,
    Push,
    Pop,
    Library,
}

// Bounds apply to the number of operands and simultaneous scopes, never to
// the length of a sequence of option updates.
const LIMIT: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Default, kani::Arbitrary)]
struct Searches {
    flags: [bool; LIMIT],
    len: usize,
}

impl Searches {
    fn push(&mut self, archive: bool) {
        self.flags[self.len] = archive;
        self.len += 1;
    }

    fn pop(&mut self) -> Option<bool> {
        self.len = self.len.checked_sub(1)?;
        Some(self.flags[self.len])
    }

    fn at(&self, index: usize) -> Option<bool> {
        (index < self.len).then(|| self.flags[index])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Default, kani::Arbitrary)]
struct Contract {
    shared: bool,
    pie: bool,
    partial: bool,
    shared_seen: bool,
    search_archive: bool,
    saved: Searches,
    operands: Searches,
    // None means use the output-mode default. True requests a diagnostic.
    objects: Option<bool>,
    libraries: Option<bool>,
    warn: bool,
    keep: bool,
    quiet: bool,
    fatal: bool,
}

impl Contract {
    fn valid_modes(self, lld: bool) -> bool {
        if lld {
            self.shared == self.shared_seen
        } else {
            (!self.shared || self.shared_seen)
                && u8::from(self.shared) + u8::from(self.pie) + u8::from(self.partial) <= 1
                && (!self.quiet || self.keep)
        }
    }

    fn step(&mut self, lld: bool, token: Token) -> bool {
        use Token::{
            AllowLibrary, Archive, Defs, DisallowLibrary, Dynamic, Error, Executable, Fatal, IgnoreAll,
            IgnoreLibraries, IgnoreObjects, Keep, Library, Nonfatal, Partial, Pie, Pop, Push, Quiet, ReportAll, Shared,
            Static, Undefs, Warn,
        };
        match token {
            Shared | Pie | Executable | Partial => {
                if !lld {
                    if (token == Partial && (self.shared || self.pie))
                        || (self.partial && matches!(token, Shared | Pie))
                    {
                        return false;
                    }
                    self.shared = token == Shared;
                    self.partial = token == Partial;
                    self.pie = token == Pie;
                    self.search_archive |= self.partial;
                } else {
                    self.shared |= token == Shared;
                    self.partial |= token == Partial;
                    if matches!(token, Pie | Executable) {
                        self.pie = token == Pie;
                    }
                }
                self.shared_seen |= token == Shared;
            }
            Static | Archive | Dynamic => self.search_archive = token != Dynamic,
            ReportAll | IgnoreAll | IgnoreObjects | IgnoreLibraries => {
                self.objects = Some(matches!(token, ReportAll | IgnoreLibraries));
                self.libraries = Some(matches!(token, ReportAll | IgnoreObjects));
            }
            Defs | Undefs => self.objects = Some(token == Defs),
            AllowLibrary | DisallowLibrary => self.libraries = Some(token == DisallowLibrary),
            Warn | Error => self.warn = token == Warn,
            Keep => self.keep = true,
            Fatal | Nonfatal => self.fatal = token == Fatal,
            Quiet => {
                self.quiet = true;
                self.keep |= !lld;
            }
            Library => self.operands.push(self.search_archive),
            Push => self.saved.push(self.search_archive),
            Pop => {
                let Some(saved) = self.saved.pop() else { return false };
                self.search_archive = saved;
            }
        }
        true
    }
}

// Relation between the independent prefix and Bald's representation. Distinguish
// an explicit setting from the default even when they currently agree.
fn global_state_matches(s: &ParseState<'_>, d: &Diagnostics, m: Contract) -> bool {
    let link = &s.elf_link;
    let (object, valid) = match link.unresolved {
        Unresolved::Default => (link.z.no_undefined.then_some(true), true),
        Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => (Some(false), !link.z.no_undefined),
        Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => (Some(true), true),
    };
    let consistent =
        link.unresolved == Unresolved::Default || link.unresolved.ignores_shared_libs() == link.allow_shlib_undefined;
    valid
        && consistent
        && object == m.objects
        && (link.report_shlib_undefined, link.allow_shlib_undefined)
            == (m.libraries == Some(true), m.libraries == Some(false))
        && (s.common.shared, s.elf_layout.pie, s.common.relocatable, s.common.shared_seen)
            == (m.shared, m.pie, m.partial, m.shared_seen)
        && !s.elf_layout.static_mode
        && s.input.link_static == m.search_archive
        && (s.common.fatal_warnings, s.common.no_warnings, link.noinhibit_exec) == (m.fatal, m.quiet, m.keep)
        && (d.silenced(), d.recovering_errors()) == (m.quiet, m.keep)
        && (link.undef_action == UndefAction::ReportOnly) == (m.keep && (s.common.lld || !m.warn))
        && (link.undef_action == UndefAction::Fail) == (!m.warn && !m.keep)
}

fn represents(s: &ParseState<'_>, diag: &Diagnostics, m: Contract) -> bool {
    global_state_matches(s, diag, m)
        && s.input.inputs.len() == 1 + m.operands.len
        && (0..LIMIT).all(|i| s.input.inputs.get(1 + i).map(|input| input.link_static) == m.operands.at(i))
        && s.input_stack.len() == m.saved.len
}

fn entry(s: &mut ParseState<'_>) {
    s.input.inputs = Vec::with_capacity(1 + LIMIT);
    s.input.push(InputKind::File("entry.o".into()));
    s.input_stack = Vec::with_capacity(LIMIT);
}

#[kani::proof]
fn cli_contract_defaults() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let lld = kani::any();
    s.set_lld(lld, Vec::new());
    assert_eq!(s.common.lld, lld);
    entry(s);
    let model = Contract::default();
    assert!(model.valid_modes(lld));
    assert!(represents(s, &Diagnostics::default(), model));
}

fn seed_globals(s: &mut ParseState<'_>, d: &Diagnostics, m: Contract, lld: bool) {
    kani::assume(m.operands.len <= LIMIT && m.saved.len <= LIMIT);
    s.common.lld = lld;
    kani::assume(m.valid_modes(lld));
    (s.common.shared, s.elf_layout.pie, s.common.relocatable, s.common.shared_seen) =
        (m.shared, m.pie, m.partial, m.shared_seen);
    s.input.link_static = m.search_archive;
    let link = &mut s.elf_link;
    link.unresolved = match kani::any::<u8>() {
        0 => Unresolved::IgnoreAll,
        1 => Unresolved::ReportAll,
        2 => Unresolved::IgnoreInObjectFiles,
        3 => Unresolved::IgnoreInSharedLibs,
        _ => Unresolved::Default,
    };
    link.z.no_undefined = kani::any();
    link.report_shlib_undefined = m.libraries == Some(true);
    link.allow_shlib_undefined = m.libraries == Some(false);
    (s.common.fatal_warnings, s.common.no_warnings, link.noinhibit_exec) = (m.fatal, m.quiet, m.keep);
    if m.quiet {
        d.silence();
    }
    if m.keep {
        d.allow_recovered_errors();
    }
    link.undef_action = if m.keep && (lld || !m.warn) {
        UndefAction::ReportOnly
    } else if m.warn {
        UndefAction::Warn
    } else {
        UndefAction::Fail
    };
    kani::assume(global_state_matches(s, d, m));
}

// The vectors start with enough room for the modeled command. Building all
// slots before truncating keeps allocation sizes independent of symbolic input.
fn seed_positions(s: &mut ParseState<'_>, m: Contract) {
    entry(s);
    for i in 0..LIMIT {
        s.input.link_static = m.saved.flags[i];
        InputScope::new(&mut s.input, &mut s.input_stack).push_state();
        s.input.link_static = m.operands.flags[i];
        s.input.push(InputKind::Lib(String::new()));
    }
    s.input_stack.truncate(m.saved.len);
    s.input.inputs.truncate(1 + m.operands.len);
    s.input.link_static = m.search_archive;
}

fn apply(s: &mut ParseState<'_>, diag: &Diagnostics, token: Token) -> bool {
    use Token::{
        AllowLibrary, Archive, Defs, DisallowLibrary, Dynamic, Error, Executable, Fatal, IgnoreAll, IgnoreLibraries,
        IgnoreObjects, Keep, Library, Nonfatal, Partial, Pie, Pop, Push, Quiet, ReportAll, Shared, Static, Undefs,
        Warn,
    };
    match token {
        Partial | Shared | Pie | Executable | Static | Archive | Dynamic => {
            let flag = match token {
                Partial => "-r",
                Shared => "-shared",
                Pie => "-pie",
                Executable => "-no-pie",
                Static => "-static",
                Archive => "-Bstatic",
                _ => "-Bdynamic",
            };
            return support::dispatch(s, flag) == Ok(true);
        }
        ReportAll => s.elf_link.set_unresolved(Unresolved::ReportAll),
        IgnoreAll => s.elf_link.set_unresolved(Unresolved::IgnoreAll),
        IgnoreObjects => s.elf_link.set_unresolved(Unresolved::IgnoreInObjectFiles),
        IgnoreLibraries => s.elf_link.set_unresolved(Unresolved::IgnoreInSharedLibs),
        Defs => s.elf_link.set_no_undefined(),
        Undefs => s.elf_link.set_undefs(),
        AllowLibrary | DisallowLibrary => s.elf_link.set_allow_shlib_undefined(token == AllowLibrary),
        Warn | Error | Keep | Fatal | Nonfatal | Quiet => {
            let flag = match token {
                Warn => "--warn-unresolved-symbols",
                Error => "--error-unresolved-symbols",
                Keep => "--noinhibit-exec",
                Fatal => "--fatal-warnings",
                Nonfatal => "--no-fatal-warnings",
                _ => "-w",
            };
            return unresolved_action::apply(&mut s.common, &mut s.elf_link, diag, false, flag);
        }
        Push => InputScope::new(&mut s.input, &mut s.input_stack).push_state(),
        Pop => return InputScope::new(&mut s.input, &mut s.input_stack).pop_state(),
        Library => s.input.push(InputKind::Lib(String::new())),
    }
    true
}

#[kani::proof]
#[kani::unwind(32)]
fn cli_contract_transition() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let diag = Diagnostics::default();
    let lld = kani::any();
    let mut model: Contract = kani::any();
    seed_globals(s, &diag, model, lld);
    seed_positions(s, model);
    let token: Token = kani::any();
    kani::assume(token != Token::Push || model.saved.len < LIMIT);
    kani::assume(token != Token::Library || model.operands.len < LIMIT);
    let ok = model.step(lld, token);
    assert_eq!(apply(s, &diag, token), ok);
    assert_eq!(s.common.lld, lld);
    if ok {
        assert!(model.valid_modes(lld));
        assert!(represents(s, &diag, model));
        kani::cover!(
            token == Token::Pop && model.saved.len == 2 && model.operands.len == LIMIT,
            "nested pop preserves four operands"
        );
        for _ in 0..LIMIT {
            let Some(saved) = model.saved.pop() else { break };
            assert!(InputScope::new(&mut s.input, &mut s.input_stack).pop_state());
            assert_eq!(s.input.link_static, saved);
        }
    }
}

#[kani::proof]
#[kani::unwind(7)]
fn cli_contract_outcome() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let diag = Diagnostics::default();
    let lld = kani::any();
    let m: Contract = kani::any();
    seed_globals(s, &diag, m, lld);

    let expected_kind = match (m.partial, m.shared, m.pie) {
        (true, false, false) => Some(OutputKind::Relocatable),
        (false, true, false) => Some(OutputKind::Shared),
        (false, false, true) => Some(OutputKind::Pie),
        (false, false, false) => Some(OutputKind::Executable),
        _ => None,
    };
    let kind = OutputKind::resolve_for_driver(s.common.shared, s.elf_layout.pie, s.common.relocatable, s.common.lld);
    assert_eq!(kind.ok(), expected_kind);
    let Ok(kind) = kind else { return };
    // The transition proof establishes the search bit at every position. Use
    // those bits to exercise the production slice finalizer without a second
    // proof of heap allocation and stack reconstruction.
    let mut inputs = ManuallyDrop::new(std::array::from_fn::<_, { 1 + LIMIT }, _>(|i| {
        if i == 0 {
            s.input.input(InputKind::File("entry.o".into()), true)
        } else {
            s.input.link_static = m.operands.flags[i - 1];
            s.input.input(InputKind::Lib(String::new()), false)
        }
    }));
    finish_library_search(&mut inputs[..1 + m.operands.len], s.common.relocatable);
    s.elf_link.keep_shared_unresolved(&s.common);
    let link = &s.elf_link;
    let mut reports = 0u64;
    let mut expected_report = false;
    let mut partial_override = false;
    let mut saw_archive = false;
    let mut saw_dso = false;
    for i in 0..LIMIT {
        let Some(captured) = m.operands.at(i) else { break };
        let archive = inputs[1 + i].link_static;
        assert_eq!(archive, captured || m.partial);
        partial_override |= m.partial && !captured;
        saw_archive |= archive;
        saw_dso |= !archive;
        let report = if archive {
            link.unresolved.checks_object_undefined(kind, link.z.no_undefined)
        } else {
            link.unresolved.checks_shlib_undefined(kind, link.allow_shlib_undefined, link.report_shlib_undefined)
        };
        let source_reports = !m.partial && (if captured { m.objects } else { m.libraries }).unwrap_or(!m.shared_seen);
        assert_eq!(report, source_reports);
        reports += u64::from(report);
        expected_report |= source_reports;
    }
    let report = reports != 0;
    let level = link.undef_action.diagnostic(lld);
    let warnings = if level == UndefAction::Warn && !diag.silenced() { reports } else { 0 };
    let counted = warnings != 0;
    let hard_error = report && level == UndefAction::Fail;
    let blocked = warnings_block_output(s.common.fatal_warnings, warnings, !lld && link.noinhibit_exec);
    let warn = m.warn || (lld && m.keep);
    let silent = !expected_report || (m.quiet && (!lld || warn));
    let published = !expected_report || if lld { warn && (m.quiet || !m.fatal) } else { m.keep || (warn && !m.fatal) };
    assert_eq!(!hard_error && !blocked, published);
    assert_eq!(!report || (level != UndefAction::Fail && diag.silenced()), silent);
    assert_eq!(counted && !(lld && s.common.fatal_warnings), !silent && warn && (!lld || !m.fatal));
    kani::cover!(
        m.operands.len == LIMIT && saw_archive && saw_dso && warnings == 2 && !blocked,
        "four operands with mixed providers and two warnings"
    );
    kani::cover!(partial_override && !report, "partial output changes the provider");
    kani::cover!(
        !lld && m.shared_seen && !m.shared && saw_dso && !report && m.objects == Some(true),
        "GNU preserves the DSO default after shared output"
    );
    kani::cover!(lld && saw_archive && counted && blocked && m.keep, "LLD fatal warning blocks forced archive output");
}

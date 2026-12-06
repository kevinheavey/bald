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

#[derive(Clone, Copy, Debug, PartialEq, Default, kani::Arbitrary)]
struct Contract {
    shared: bool,
    pie: bool,
    partial: bool,
    shared_seen: bool,
    search_archive: bool,
    saved: Option<bool>,
    library: Option<bool>,
    // None means use the output-mode default. True requests a diagnostic.
    objects: Option<bool>,
    libraries: Option<bool>,
    warn: bool,
    keep: bool,
    quiet: bool,
    fatal: bool,
}

impl Contract {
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
            Library => self.library = Some(self.search_archive),
            Push => self.saved = Some(self.search_archive),
            Pop => {
                let Some(saved) = self.saved.take() else { return false };
                self.search_archive = saved;
            }
        }
        true
    }
}

// Relation between the independent prefix and Bald's representation. Distinguish
// an explicit setting from the default even when they currently agree.
fn represents(s: &ParseState<'_>, d: &Diagnostics, m: Contract) -> bool {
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
        && s.input.inputs.len() == 1 + usize::from(m.library.is_some())
        && s.input.inputs.get(1).map(|input| input.link_static) == m.library
        && s.input_stack.len() == usize::from(m.saved.is_some())
        && (s.common.fatal_warnings, s.common.no_warnings, link.noinhibit_exec) == (m.fatal, m.quiet, m.keep)
        && (d.silenced(), d.recovering_errors()) == (m.quiet, m.keep)
        && (link.undef_action == UndefAction::ReportOnly) == (m.keep && (s.common.lld || !m.warn))
        && (link.undef_action == UndefAction::Fail) == (!m.warn && !m.keep)
}

fn entry(s: &mut ParseState<'_>) {
    s.input.inputs = Vec::with_capacity(2);
    s.input.push(InputKind::File("entry.o".into()));
    s.input_stack = Vec::with_capacity(1);
}

#[kani::proof]
fn cli_contract_defaults() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let lld = kani::any();
    s.set_lld(lld, Vec::new());
    assert_eq!(s.common.lld, lld);
    entry(s);
    assert!(represents(s, &Diagnostics::default(), Contract::default()));
}

fn seed(s: &mut ParseState<'_>, d: &Diagnostics, m: Contract, lld: bool) {
    s.common.lld = lld;
    kani::assume(if lld {
        m.shared == m.shared_seen
    } else {
        (!m.shared || m.shared_seen)
            && u8::from(m.shared) + u8::from(m.pie) + u8::from(m.partial) <= 1
            && (!m.quiet || m.keep)
    });
    (s.common.shared, s.elf_layout.pie, s.common.relocatable, s.common.shared_seen) =
        (m.shared, m.pie, m.partial, m.shared_seen);
    entry(s);
    if let Some(saved) = m.saved {
        s.input.link_static = saved;
        InputScope::new(&mut s.input, &mut s.input_stack).push_state();
    }
    if let Some(search) = m.library {
        s.input.link_static = search;
        s.input.push(InputKind::Lib(String::new()));
    }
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
    kani::assume(represents(s, d, m));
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
#[kani::unwind(40)]
fn cli_contract_transition() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let diag = Diagnostics::default();
    let lld = kani::any();
    let mut model: Contract = kani::any();
    seed(s, &diag, model, lld);
    let token: Token = kani::any();
    kani::assume(token != Token::Push || model.saved.is_none());
    kani::assume(token != Token::Library || model.library.is_none());
    let ok = model.step(lld, token);
    assert_eq!(apply(s, &diag, token), ok);
    assert_eq!(s.common.lld, lld);
    if ok {
        assert!(represents(s, &diag, model));
        if let Some(saved) = model.saved {
            assert!(InputScope::new(&mut s.input, &mut s.input_stack).pop_state());
            assert_eq!(s.input.link_static, saved);
        }
    }
}

#[kani::proof]
#[kani::unwind(40)]
fn cli_contract_outcome() {
    let mut storage = ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    let diag = Diagnostics::default();
    let lld = kani::any();
    let m: Contract = kani::any();
    seed(s, &diag, m, lld);
    let Some(captured) = m.library else { return };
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
    finish_library_search(&mut s.input.inputs, s.common.relocatable);
    let archive = s.input.inputs[1].link_static;
    assert_eq!(archive, captured || m.partial);
    s.elf_link.keep_shared_unresolved(&s.common);
    let link = &s.elf_link;
    let report = if archive {
        link.unresolved.checks_object_undefined(kind, link.z.no_undefined)
    } else {
        link.unresolved.checks_shlib_undefined(kind, link.allow_shlib_undefined, link.report_shlib_undefined)
    };
    let expected_report = !m.partial && (if captured { m.objects } else { m.libraries }).unwrap_or(!m.shared_seen);
    assert_eq!(report, expected_report);
    let level = link.undef_action.diagnostic(lld);
    let counted = report && level == UndefAction::Warn && !diag.silenced();
    let hard_error = report && level == UndefAction::Fail;
    let blocked = warnings_block_output(s.common.fatal_warnings, u64::from(counted), !lld && link.noinhibit_exec);
    let warn = m.warn || (lld && m.keep);
    let silent = !expected_report || (m.quiet && (!lld || warn));
    let published = !expected_report || if lld { warn && (m.quiet || !m.fatal) } else { m.keep || (warn && !m.fatal) };
    assert_eq!(!hard_error && !blocked, published);
    assert_eq!(!report || (level != UndefAction::Fail && diag.silenced()), silent);
    assert_eq!(counted && !(lld && s.common.fatal_warnings), !silent && warn && (!lld || !m.fatal));
    kani::cover!(m.partial && !captured && archive && !report, "partial output changes the provider");
    kani::cover!(
        !lld && m.shared_seen && !m.shared && !archive && !report && m.objects == Some(true),
        "GNU preserves the DSO default after shared output"
    );
    kani::cover!(lld && archive && counted && blocked && m.keep, "LLD fatal warning blocks forced archive output");
}

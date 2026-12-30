//! Text stubs in YAML, as the reader of ordinary ones finds them.

use crate::{Inlined, MachoDylib, reexports};
use bald_macho_tbd_lines::{Keep, Library, Lists, Stub, Want};

pub(crate) struct Names<'a, const EXPORTS: bool>(pub(crate) &'a dyn Fn(&[u8]) -> bool);

impl<const EXPORTS: bool> Keep for Names<'_, EXPORTS> {
    fn keep(&self, name: &[u8]) -> bool {
        name.starts_with(b"$ld$") || (EXPORTS && (self.0)(name))
    }
    fn runtime(&self) -> bool {
        EXPORTS
    }
}

pub(crate) fn target(arch: &str, implicit: bool) -> Want<'_> {
    let (cpu, platform) = arch.split_once('-').unwrap_or((arch, ""));
    Want { cpu, platform, implicit }
}

/// The stub, or where it has something unusual that needs a full parser.
pub(crate) fn parse<const EXPORTS: bool>(
    text: &str,
    arch: &str,
    keep: &dyn Fn(&[u8]) -> bool,
    implicit: bool,
) -> Result<MachoDylib, usize> {
    let stub = bald_macho_tbd_lines::read(text, &target(arch, implicit), &Names::<EXPORTS>(keep))?;
    if stub.libraries.is_empty() { Err(0) } else { Ok(record(stub)) }
}

/// The driver's record of a stub, which has a library.
pub(crate) fn record(stub: Stub) -> MachoDylib {
    let Stub { lists, libraries, clients, umbrella } = stub;
    let Lists { exports, weak_exports, thread_local_exports, mut reexported } = lists;
    let ends = |next: Option<&Library>| match next {
        Some(next) => (next.exports, next.weak_exports, next.thread_local_exports, next.reexported),
        None => (exports.len(), weak_exports.len(), thread_local_exports.len(), reexported.len()),
    };
    let own = ends(libraries.get(1)).3;
    let others = libraries.len().saturating_sub(1);
    let mut children = Vec::with_capacity(others);
    let mut edges = Vec::with_capacity(others);
    let mut index = 1;
    while let Some(library) = libraries.get(index) {
        index += 1;
        let (exports, weak_exports, thread_local_exports, reexported) = ends(libraries.get(index));
        edges.push(library.reexported - own..reexported - own);
        children.push(Inlined {
            install_name: library.install_name.clone(),
            exports: library.exports..exports,
            weak_exports: library.weak_exports..weak_exports,
            thread_local_exports: library.thread_local_exports..thread_local_exports,
            compatibility_version: library.compatibility_version,
            current_version: library.current_version,
            reexported: false,
            allowable_clients: library.clients,
            app_extension_unsafe: library.app_extension_unsafe,
        });
    }
    let root = libraries.into_iter().next().unwrap_or_default();
    let mut external = reexported.split_off(own);
    let mut dylib = MachoDylib {
        app_extension_unsafe: root.app_extension_unsafe,
        install_name: root.install_name,
        own_exports: exports.len(),
        exports,
        weak_exports,
        thread_local_exports,
        reexported,
        compatibility_version: root.compatibility_version,
        current_version: root.current_version,
        inlined: children,
        allowable_clients: clients,
        parent_umbrella: umbrella,
        ..MachoDylib::default()
    };
    reexports::resolve(&mut dylib, &mut external, &edges);
    dylib
}

/// The line of `text` that has the byte `at`.
#[cold]
pub(crate) fn line(text: &str, at: usize) -> usize {
    text.as_bytes()[..at].iter().filter(|&&byte| byte == b'\n').count() + 1
}

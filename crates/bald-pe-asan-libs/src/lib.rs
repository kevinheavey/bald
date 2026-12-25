//! MSVC's `/INFERASANLIBS`: `cl /fsanitize=address` objects carry the
//! directive, and link.exe then adds the AddressSanitizer runtime that matches
//! the C runtime in use. Both CRTs take the DLL runtime's import library, and
//! link all of the CRT's thunk library, which registers the runtime through
//! CRT initializers no symbol reaches. The object names the VC AddressSanitizer
//! library itself. An explicitly requested component selects the runtime
//! family for its companion. `/INFERASANLIBS:NO` on the command line turns this off.
use std::path::{Path, PathBuf};

use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_I386};
use rustc_hash::FxHashSet;

/// The requester `/INFERASANLIBS` libraries report.
pub const SOURCE: &str = "/INFERASANLIBS";

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum InferenceRequest {
    #[default]
    Unrequested,
    Requested(u16),
    Disabled,
}
/// What the directive stream says about AddressSanitizer runtimes.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Inference {
    /// The machine of the first object that asks.
    request: InferenceRequest,
    /// The first C runtime a `/DEFAULTLIB` names, as `crt_kind` reports it.
    crt: Option<bool>,
}

/// Whether `name` (a library name or path) is a C runtime, and whether that
/// runtime is the DLL one (`msvcrt[d]`) rather than the static one (`libcmt[d]`).
pub fn crt_kind(name: &[u8]) -> Option<bool> {
    let file = name.rsplit(|&byte| byte == b'/' || byte == b'\\').next().unwrap_or(name);
    let stem =
        file.len().checked_sub(4).filter(|&at| file[at..].eq_ignore_ascii_case(b".lib")).map_or(file, |at| &file[..at]);
    let lower = stem.to_ascii_lowercase();
    match lower.as_slice() {
        b"msvcrt" | b"msvcrtd" => Some(true),
        b"libcmt" | b"libcmtd" => Some(false),
        _ => None,
    }
}

/// The two spellings a Windows ASan component can have.
#[derive(Clone, Copy)]
struct Library {
    stem: &'static str,
    arch: &'static str,
}

impl Library {
    pub fn name(self, suffixed: bool) -> String {
        if suffixed { format!("{}-{}.lib", self.stem, self.arch) } else { format!("{}.lib", self.stem) }
    }

    /// Whether an explicit library matches this component and uses an architecture suffix.
    pub fn spelling(self, name: &[u8]) -> Option<bool> {
        let file = name.rsplit(|&byte| byte == b'/' || byte == b'\\').next()?;
        let (stem, extension) = file.split_at_checked(file.len().checked_sub(4)?)?;
        if !extension.eq_ignore_ascii_case(b".lib") {
            return None;
        }
        let (prefix, suffix) = stem.split_at_checked(self.stem.len())?;
        if !prefix.eq_ignore_ascii_case(self.stem.as_bytes()) {
            return None;
        }
        if suffix.is_empty() {
            return Some(false);
        }
        suffix.strip_prefix(b"-")?.eq_ignore_ascii_case(self.arch.as_bytes()).then_some(true)
    }
}

/// Supplied ASan archives, in input order, with their whole-archive status.
#[derive(Default)]
pub struct Archives(Vec<(PathBuf, bool)>);

impl Archives {
    pub fn record(&mut self, path: &Path, name: &[u8], whole: bool) {
        if name.starts_with(b"clang_rt.asan_") {
            if let Some((_, expanded)) = self.0.iter_mut().find(|(input, _)| input == path) {
                *expanded |= whole;
            } else {
                self.0.push((path.to_path_buf(), whole));
            }
        }
    }

    pub fn promote(&mut self, path: &Path) {
        if let Some((_, whole)) = self.0.iter_mut().find(|(input, _)| input == path) {
            *whole = true;
        }
    }
}

/// How to bring in an ASan component.
pub enum Request {
    /// Expand a supplied thunk in whole-archive mode.
    Promote(PathBuf),
    /// Try the companion's directory first, then the normal library search.
    Search { name: String, sibling: Option<PathBuf>, whole: bool },
}

impl Inference {
    /// Whether an object or the command line has asked, without `:NO`.
    pub fn requested(&self) -> bool {
        matches!(self.request, InferenceRequest::Requested(_))
    }

    /// Note one directive of an object for `machine` (or of the command line).
    pub fn observe(&mut self, option: DirectiveOption, value: Option<&[u8]>, command_line: bool, machine: u16) {
        if option == DirectiveOption::InferAsanLibs {
            if value.is_some_and(|value| value.eq_ignore_ascii_case(b"no")) {
                if command_line {
                    self.request = InferenceRequest::Disabled;
                }
            } else if self.request == InferenceRequest::Unrequested {
                self.request = InferenceRequest::Requested(machine);
            }
        } else if self.crt.is_none() && option == DirectiveOption::DefaultLib {
            self.crt = value.and_then(crt_kind);
        }
    }

    /// The runtime import library and the CRT-specific thunk to link whole.
    /// A command-line request defaults to x64 unless an i386 object asks.
    fn libraries(&self, loaded: &FxHashSet<Vec<u8>>) -> Option<[Library; 2]> {
        let InferenceRequest::Requested(machine) = self.request else {
            return None;
        };
        let arch = match machine {
            IMAGE_FILE_MACHINE_I386 => "i386",
            IMAGE_FILE_MACHINE_AMD64 | 0 => "x86_64",
            _ => return None,
        };
        // An explicitly supplied CRT counts when no directive names one,
        // looked up in a fixed order.
        let dll = self.crt.or_else(|| {
            ["msvcrt.lib", "msvcrtd.lib", "libcmt.lib", "libcmtd.lib"]
                .into_iter()
                .find(|name| loaded.contains(name.as_bytes()))
                .map(|name| name.starts_with("msvcrt"))
        })?;
        let thunk = if dll { "clang_rt.asan_dynamic_runtime_thunk" } else { "clang_rt.asan_static_runtime_thunk" };
        Some([Library { stem: "clang_rt.asan_dynamic", arch }, Library { stem: thunk, arch }])
    }

    /// Let named runtimes in /DEFAULTLIB enter in directive order, including
    /// the effects of /NODEFAULTLIB, before choosing their companions.
    pub fn has_default_requests<'a>(
        &self,
        loaded: &FxHashSet<Vec<u8>>,
        mut directives: impl Iterator<Item = (DirectiveOption, Option<&'a [u8]>)>,
    ) -> bool {
        self.libraries(loaded).is_some_and(|libraries| {
            directives.any(|(option, value)| {
                option == DirectiveOption::DefaultLib
                    && value.is_some_and(|name| libraries.iter().any(|library| library.spelling(name).is_some()))
            })
        })
    }

    pub fn requests(&self, loaded: &FxHashSet<Vec<u8>>, archives: &Archives) -> [Option<Request>; 2] {
        let Some(libraries) = self.libraries(loaded) else { return [None, None] };
        let supplied = libraries.map(|library| {
            archives
                .0
                .iter()
                .find_map(|(path, whole)| Some((path, library.spelling(path.file_name()?.as_encoded_bytes())?, *whole)))
        });
        std::array::from_fn(|index| {
            let whole = index == 1;
            if let Some((path, _, expanded)) = supplied[index] {
                return (whole && !expanded).then(|| Request::Promote(path.clone()));
            }
            let other = supplied[1 - index];
            let name = libraries[index].name(other.is_none_or(|(_, suffixed, _)| suffixed));
            let sibling = other
                .and_then(|(path, _, _)| path.parent())
                .filter(|dir| !dir.as_os_str().is_empty())
                .map(|dir| dir.join(&name));
            Some(Request::Search { name, sibling, whole })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn libraries(directives: &[(&str, Option<&str>, bool, u16)], loaded: &[&str]) -> Vec<String> {
        let mut inference = Inference::default();
        for &(option, value, command_line, machine) in directives {
            inference.observe(
                DirectiveOption::of(option.as_bytes()).expect("an option"),
                value.map(str::as_bytes),
                command_line,
                machine,
            );
        }
        inference
            .libraries(&loaded.iter().map(|name| name.as_bytes().to_vec()).collect())
            .into_iter()
            .flatten()
            .map(|library| library.name(true))
            .collect()
    }

    #[test]
    fn the_first_crt_selects_the_thunk_and_the_machine_its_architecture() {
        let msvcrt = [("DEFAULTLIB", Some("MSVCRT"), false, IMAGE_FILE_MACHINE_AMD64)];
        let ask = ("InferAsanLibs", None, false, IMAGE_FILE_MACHINE_AMD64);
        assert_eq!(
            libraries(&[msvcrt[0], ("defaultlib", Some("libcmt.lib"), false, 0), ask], &[]),
            ["clang_rt.asan_dynamic-x86_64.lib", "clang_rt.asan_dynamic_runtime_thunk-x86_64.lib"]
        );
        let i386 = ("inferasanlibs", None, false, IMAGE_FILE_MACHINE_I386);
        assert_eq!(
            libraries(&[("defaultlib", Some("LIBCMTD"), false, IMAGE_FILE_MACHINE_I386), i386], &[]),
            ["clang_rt.asan_dynamic-i386.lib", "clang_rt.asan_static_runtime_thunk-i386.lib"]
        );
        // An explicit CRT input stands in for a directive.
        assert_eq!(libraries(&[ask], &["kernel32.lib", "msvcrtd.lib"]).len(), 2);
    }

    #[test]
    fn nothing_is_inferred_without_a_request_a_crt_or_a_known_machine_or_after_no() {
        let msvcrt = ("defaultlib", Some("msvcrt"), false, IMAGE_FILE_MACHINE_AMD64);
        let ask = ("inferasanlibs", None, false, IMAGE_FILE_MACHINE_AMD64);
        assert!(libraries(&[msvcrt], &["msvcrt.lib"]).is_empty());
        assert!(libraries(&[ask, ("defaultlib", Some("oldnames"), false, 0)], &["kernel32.lib"]).is_empty());
        assert!(libraries(&[msvcrt, ("inferasanlibs", None, false, 0xaa64)], &[]).is_empty());
        // Only the command line's :NO overrides an object's request.
        assert!(libraries(&[("inferasanlibs", Some("no"), true, 0), msvcrt, ask], &[]).is_empty());
        assert_eq!(libraries(&[("inferasanlibs", Some("NO"), false, 0), msvcrt, ask], &[]).len(), 2);
        // The command line can ask on its own.
        assert_eq!(libraries(&[("inferasanlibs", None, true, 0), msvcrt], &[]).len(), 2);
    }

    #[test]
    fn crt_names_ignore_case_directories_and_the_lib_extension() {
        assert_eq!(crt_kind(b"C:\\VC\\lib\\x64\\MSVCRT.LIB"), Some(true));
        assert_eq!(crt_kind(b"/sdk/libcmtd"), Some(false));
        assert_eq!(crt_kind(b"msvcrt.lib.bak"), None);
        assert_eq!(crt_kind(b"ucrt.lib"), None);
    }
}

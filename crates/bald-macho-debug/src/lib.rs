pub mod address;

use bald_macho_input::MachoObject;
use std::path::{Path, PathBuf};

/// Resolves the absolute paths a debug map's `N_OSO` entries should name.
///
/// A debug-map consumer resolves this path in its own process. Emitting the
/// relative command-line spelling therefore makes `dsymutil` lose the object
/// as soon as it runs from another directory. Absolute inputs need no process
/// context; relative inputs resolve the current directory once through
/// this resolver and propagate a failed lookup rather than writing a broken
/// map.
pub struct OsoPathResolver {
    cwd: Option<PathBuf>,
    zero_dates: bool,
}
impl Default for OsoPathResolver {
    fn default() -> Self {
        Self { cwd: None, zero_dates: bald_env::macho_zero_ar_date() }
    }
}

impl OsoPathResolver {
    /// The source object's mtime, or the archive member's ar_date. An
    /// archive may hold several members of one name, and a universal one a
    /// slice per architecture: the member is the one holding `object`.
    pub fn timestamp(&self, name: &str, object: &bald_macho_input::MachoObject<'_>) -> std::io::Result<u64> {
        if self.zero_dates {
            return Ok(0);
        }
        // Staged by this link: the file is published only at commit.
        if object.lto_generated {
            return Ok(u64::from(object.lto_mtime));
        }
        // `archive(member)`, where either may hold parentheses: the archive
        // is the first prefix that is a file, unless the whole name is one.
        let is_file = |path: &str| std::fs::metadata(bald_input_file_name::path(path)).is_ok_and(|m| m.is_file());
        let split = (name.strip_suffix(')').filter(|_| !is_file(name))).and_then(|inner| {
            inner
                .match_indices('(')
                .map(|(at, _)| (&inner[..at], &inner[at + 1..]))
                .find(|(archive, _)| is_file(archive))
        });
        if let Some((archive, member)) = split {
            let file = std::fs::read(bald_input_file_name::path(archive))?;
            let bytes = if bald_macho_fat::is_fat(&file) {
                bald_macho_fat::fat_slice_for(archive, &file, object.cputype, Some(object.cpusubtype))
                    .map_err(std::io::Error::other)?
            } else {
                &file[..]
            };
            let thin = bytes.starts_with(bald_ar::THIN_MAGIC);
            let wanted = bald_input_file_name::restore(member.as_bytes());
            let (mut offset, mut names, mut first) = (8, &[][..], None);
            while let Ok(header) = bald_ar::Header::at(bytes, offset) {
                let found =
                    if thin { header.thin_member(bytes, &mut names) } else { header.regular_member(bytes, &mut names) };
                let Some(found) = found else {
                    break;
                };
                if found.name == Some(wanted.as_ref()) {
                    let date = std::str::from_utf8(&bytes[offset + 16..offset + 28])
                        .ok()
                        .and_then(|value| value.trim().parse().ok())
                        .unwrap_or(0);
                    if found.data.starts_with(object.data) && found.data.len() - object.data.len() < 8 {
                        return Ok(date);
                    }
                    first.get_or_insert(date);
                }
                offset = found.next;
            }
            return first.ok_or_else(|| std::io::Error::other("debug-map archive member is missing"));
        }
        let metadata = match std::fs::metadata(bald_input_file_name::path(name)) {
            Ok(metadata) => metadata,
            // In-memory LTO objects have no filesystem timestamp.
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(0),
            Err(error) => return Err(error),
        };
        Ok(metadata.modified()?.duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_secs())
    }

    /// The `N_OSO` path of `object`. An LTO object that no file keeps
    /// (`<lto:0>`) gets ld64.lld's fixed name, not one in this directory.
    pub fn resolve_object(&mut self, object: &MachoObject<'_>) -> std::io::Result<Vec<u8>> {
        if object.lto_generated && object.name.starts_with("<lto:") {
            return Ok(b"/tmp/lto.tmp".to_vec());
        }
        self.resolve(&object.name)
    }

    pub fn resolve(&mut self, name: &str) -> std::io::Result<Vec<u8>> {
        self.resolve_with(name, std::env::current_dir)
    }

    fn resolve_with(
        &mut self,
        name: &str,
        resolve_cwd: impl FnOnce() -> std::io::Result<PathBuf>,
    ) -> std::io::Result<Vec<u8>> {
        // An archive member is spelled `libfoo.a(bar.o)`; only the part before
        // the parenthesis is a path.
        let (path, member) = match name.find('(') {
            Some(i) if name.ends_with(')') => (&name[..i], &name[i..]),
            _ => (name, ""),
        };
        let path = bald_input_file_name::path(path);
        if path.is_absolute() {
            return Ok(oso_name(&path, member));
        }
        if let Some(cwd) = self.cwd.as_deref() {
            return Ok(oso_name(&cwd.join(path.as_ref()), member));
        }
        let cwd = resolve_cwd()?;
        let resolved = oso_name(&cwd.join(path.as_ref()), member);
        self.cwd = Some(cwd);
        Ok(resolved)
    }
}

/// Apply ld64's byte prefix to an absolute N_OSO name, for cold and retained links.
pub fn strip_oso_prefix(path: &mut Vec<u8>, prefix: Option<&str>) {
    if let Some(prefix) = prefix {
        let prefix = bald_input_file_name::decode(prefix);
        if path.starts_with(&prefix) {
            path.drain(..prefix.len());
        }
    }
}

fn oso_name(path: &Path, member: &str) -> Vec<u8> {
    let mut bytes = path.as_os_str().as_encoded_bytes().to_vec();
    bytes.extend_from_slice(&bald_input_file_name::restore(member.as_bytes()));
    bytes
}

/// The source path a debug-info object was compiled from.
///
/// Needed for the DEBUG MAP: ld64 does not copy DWARF into the linked image,
/// it emits stabs naming each object file (N_OSO) and the source it came from
/// (N_SO), and the debugger reads the DWARF out of the objects on demand.
/// Nothing else in the object carries that path — clang emits no stabs — so
/// it has to come from the compile unit's `DW_AT_name`.
///
/// Only the first DIE of a source-bearing unit is read, which is the one
/// attribute this needs; anything unrecognised makes it give up rather than
/// guess, and the caller falls back to the object's own path.
pub fn dwarf_source_path(obj: &MachoObject) -> Option<String> {
    // Split objects have thousands of sections: find the DWARF ones once,
    // rather than scanning them all for each name the parse asks for.
    let dwarf: Vec<&bald_macho_input::MachoSection> =
        obj.sections.iter().filter(|s| s.in_segment(bald_macho_types::Segment::Dwarf)).collect();
    let sect =
        |name: &str| -> Option<&[u8]> { dwarf.iter().find(|s| s.sectname == name).map(|s| obj.section_bytes(s)) };
    bald_macho_sans_debug::source_path(sect)
}

#[cfg(test)]
mod path_tests {
    use super::*;

    #[test]
    fn relative_oso_paths_share_one_resolved_working_directory() {
        let mut resolver = OsoPathResolver::default();
        let build = PathBuf::from("build-root");
        let first = resolver.resolve_with("one.o", || Ok(build.clone())).unwrap();
        let second =
            resolver.resolve_with("lib.a(two.o)", || panic!("cached working directory should be reused")).unwrap();
        assert_eq!(first, build.join("one.o").as_os_str().as_encoded_bytes());
        assert_eq!(second, format!("{}(two.o)", build.join("lib.a").display()).as_bytes());
    }

    #[test]
    fn absolute_oso_paths_need_no_working_directory() {
        let mut resolver = OsoPathResolver::default();
        let archive = std::env::current_dir().unwrap().join("objects/lib.a");
        let name = format!("{}(member.o)", archive.display());
        let path = resolver
            .resolve_with(&name, || panic!("absolute object path must not query the working directory"))
            .unwrap();
        assert_eq!(path, name.as_bytes());
        assert!(resolver.cwd.is_none());
    }

    #[test]
    fn relative_oso_path_preserves_a_working_directory_failure() {
        let mut resolver = OsoPathResolver::default();
        let error = resolver
            .resolve_with("object.o", || {
                Err(std::io::Error::new(std::io::ErrorKind::NotFound, "working directory was removed"))
            })
            .unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
        assert!(resolver.cwd.is_none());
    }
}

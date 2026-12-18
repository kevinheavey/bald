//! Where a PE link looks for libraries: its search directories, and the
//! file a `-l` input names in them.
use anyhow::{Context, Result, bail};
use bald_args_common::{Input, InputKind};
use bald_args_pe::PeArgs;
use bald_input_load::InputContext;
use bald_pe_library_machine::{coff_file_machine, library_file_mismatch};
use bald_vfs_overlay::Overlay;
use std::path::PathBuf;

/// The directories a link searches for libraries: `lib_dirs`, a provisional
/// sysroot's retargeted to the machine of the first input with one, and
/// lld-link's `LIB`.
pub fn search_dirs(
    inputs: &[Input<'_>],
    input_context: &InputContext<'_>,
    pe_args: &PeArgs,
    lib_dirs: &[PathBuf],
) -> Vec<PathBuf> {
    let mut search_dirs = lib_dirs.to_vec();
    if !pe_args.provisional_sysroot_dirs.is_empty() {
        let machine = inputs.iter().find_map(|input| {
            let path = match &input.kind {
                InputKind::File(path) => std::path::Path::new(path.as_ref()),
                InputKind::NativeFile(path) => path.as_path(),
                InputKind::ScriptFile(file) => file.path.as_path(),
                InputKind::Lib(_) | InputKind::Framework(_) => return None,
            };
            coff_file_machine(&input_context.resolve(path))
        });
        if let Some(machine) = machine {
            bald_pe_library_machine::retarget_sysroot(&mut search_dirs, &pe_args.provisional_sysroot_dirs, machine);
        }
    }
    if pe_args.lld_link
        && !pe_args.lld_mingw
        && !pe_args.ignore_env
        && let Some(lib) = bald_env::get(bald_env::Var::Lib)
    {
        search_dirs.extend(bald_input_file_name::split_windows_list(&lib));
    }
    search_dirs
}

pub fn print_search_paths(lib_dirs: &[PathBuf]) -> Result<()> {
    let mut listing = String::from("Library search paths:\n  (cwd)\n");
    for dir in lib_dirs {
        let dir = dir.to_string_lossy();
        listing.push_str(&format!("  {}\n", if dir.is_empty() { "(cwd)" } else { &dir }));
    }
    use std::io::Write as _;
    writeln!(std::io::stdout().lock(), "{listing}").context("cannot write /print-search-paths output")?;
    Ok(())
}

/// What a link's `-l` inputs are searched with.
pub struct Search<'a, 'link> {
    /// A GNU-style link, not lld-link's nor ld.lld's.
    pub gnu: bool,
    pub pe_args: &'a PeArgs,
    pub lib_dirs: &'a [PathBuf],
    pub overlay: Option<&'a Overlay>,
    pub input_context: &'a InputContext<'link>,
}

impl Search<'_, '_> {
    /// The file `-l{name}` (`input`) names. A library built for another
    /// machine is skipped with a warning, as GNU ld skips it.
    pub fn find_library(
        &self,
        input: &Input<'_>,
        name: &str,
        warnings: &mut Vec<bald_pe_warning::Warning>,
    ) -> Result<PathBuf> {
        let Self { gnu, pe_args, lib_dirs, overlay, input_context } = *self;
        let candidates: Vec<String> = match name.strip_prefix(':') {
            Some(file) => vec![file.to_string()],
            None if input.link_static => {
                vec![format!("lib{name}.a"), format!("{name}.lib")]
            }
            None => {
                let mut candidates = vec![
                    format!("lib{name}.dll.a"),
                    format!("{name}.dll.a"),
                    format!("lib{name}.a"),
                    format!("{name}.lib"),
                ];
                if gnu {
                    candidates.push(format!("lib{name}.lib"));
                }
                if !pe_args.lld_link {
                    if let Some(prefix) = &pe_args.dll_search_prefix {
                        candidates.push(format!("{prefix}{name}.dll"));
                    }
                    if gnu || pe_args.dll_search_prefix.is_none() {
                        candidates.push(format!("lib{name}.dll"));
                    }
                    candidates.push(format!("{name}.dll"));
                }
                candidates
            }
        };
        let machine = pe_args.machine.filter(|_| gnu);
        let mut probe = |d: &std::path::Path, cand: &str| {
            let p = d.join(cand);
            let p = match overlay {
                Some(overlay) => {
                    overlay.resolve(&p, |path| bald_input_probe::exists(input_context.cache_recorder(), path))
                }
                None => p,
            };
            if bald_input_probe::exists(input_context.cache_recorder(), &p) {
                if machine.is_some() && library_file_mismatch(&input_context.resolve(&p), machine) {
                    if !input_context.quiet_search_mismatch() {
                        let warning = format!("skipping incompatible {} when searching for -l{name}", p.display());
                        warnings.push(warning.into());
                    }
                    return None;
                }
                return Some(p);
            }
            None
        };
        let found = if input.link_static && gnu && !name.starts_with(':') {
            candidates.iter().find_map(|cand| lib_dirs.iter().find_map(|dir| probe(dir, cand)))
        } else {
            lib_dirs.iter().find_map(|dir| candidates.iter().find_map(|cand| probe(dir, cand)))
        };
        match found {
            Some(p) => Ok(p),
            None => bail!("cannot find -l{name}"),
        }
    }
}

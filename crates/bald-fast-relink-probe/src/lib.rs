use bald_args_common::{Input, InputKind};
use bald_fast_relink_cache::{
    fast_relink, fast_relink_declining, fast_relink_with_routes, foreign_relink, null_relink, replace_relink,
};
use bald_fast_relink_plan::{
    CacheRenamePlan, FastRelinkMiss, FastVerdict, ForeignChanges, ForeignVerdict, NullUpdatePlan,
};
use bald_input_cache_state::{CacheRead, CacheRecorder};
use bald_layout_bin_names::is_crt_list_file;
use bald_script_sections::{Command, InputSpec, SecCommand, Sections};
use bald_script_sort_kind::FileSort;
use std::borrow::Cow;

pub fn direct_input_paths<'view, 'arg: 'view>(inputs: &'view [Input<'arg>]) -> impl Iterator<Item = &'arg str> + 'view {
    inputs.iter().filter_map(|input| match (&input.kind, input.direct) {
        (InputKind::File(Cow::Borrowed(path)), true) => Some(*path),
        _ => None,
    })
}

pub fn cached_fast_relink(par: &bald_par::Par, cache: CacheRead<'_>, inputs: &[Input<'_>]) -> FastVerdict {
    fast_relink(par, cache, &|| direct_input_paths(inputs).collect())
}

/// Stop changed-input inspection on routes the current backend cannot consume.
pub fn cached_fast_relink_with_routes(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    inputs: &[Input<'_>],
    allow_deferred_routes: bool,
) -> FastVerdict {
    fast_relink_with_routes(par, cache, &|| direct_input_paths(inputs).collect(), allow_deferred_routes)
}

/// [`cached_fast_relink_with_routes`] for changed inputs of `limit` bytes
/// at most, building no patch of an input that `declined`
/// (`bald_fast_relink_cache::fast_relink_declining`).
pub fn cached_fast_relink_within<'arg: 'r, 'link: 'r, 'r, const LIMIT: u64>(
    par: &bald_par::Par,
    cache: CacheRead<'link>,
    inputs: &[Input<'arg>],
    allow_deferred_routes: bool,
    retry: &mut Option<bald_fast_relink_cache::retry::ReplaceRetry<'link, 'r>>,
    declined: &(dyn Fn(&bald_fast_relink_plan::input::FileCheck<'_>, &[u8]) -> bool + Sync),
) -> FastVerdict {
    let inputs = || direct_input_paths(inputs).collect();
    fast_relink_declining(par, cache, &inputs, (allow_deferred_routes, LIMIT), Some(retry), declined)
}

/// Prove unchanged inputs without constructing a patch after content drift.
pub fn cached_null_relink(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    inputs: &[Input<'_>],
    changed: FastRelinkMiss,
) -> Result<NullUpdatePlan, FastRelinkMiss> {
    null_relink(par, cache, &|| direct_input_paths(inputs).collect(), changed)
}

/// [`cached_fast_relink`] for a backend that patches its own output.
pub fn cached_foreign_relink(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    inputs: &[Input<'_>],
    fixed_macho_inputs: &dyn bald_fast_relink_plan::ResizeProof,
) -> ForeignVerdict {
    foreign_relink(par, cache, &|| direct_input_paths(inputs).collect(), Some(fixed_macho_inputs))
}

/// [`cached_foreign_relink`] for the ELF re-placing patch.
pub fn cached_replace_relink(par: &bald_par::Par, cache: CacheRead<'_>, inputs: &[Input<'_>]) -> ForeignVerdict {
    replace_relink(par, cache, &|| direct_input_paths(inputs).collect())
}

/// Whether an ELF link's output depends on its direct inputs' names through
/// its options: a linker-script input spec naming files (or ordering by file
/// name), an `--exclude-libs` archive list, `--remap-inputs` globs, or a
/// `-b binary` input, whose symbols are named after its path. Such a link
/// must not take the positional-rename identity.
pub fn elf_input_names_matter(
    script: Option<&Sections>,
    exclude_libs: &[String],
    remap_inputs: &[(Vec<u8>, std::path::PathBuf, usize)],
    inputs: &[Input<'_>],
) -> bool {
    let named = |spec: &InputSpec| !spec.file.is_any() || !spec.exclude.is_empty() || spec.file_sort != FileSort::None;
    let script_names = script.is_some_and(|script| {
        script.commands().iter().any(|command| match command {
            Command::Discard(specs) => specs.iter().any(named),
            Command::Output(section) => section.body.iter().any(|command| match command {
                SecCommand::Input(spec) => named(spec),
                SecCommand::Assign(_) | SecCommand::Data(_) | SecCommand::Fill(_) => false,
            }),
            Command::Assign(_) | Command::Assert(..) => false,
        })
    });
    script_names
        || exclude_libs.iter().any(|name| name != "ALL")
        || !remap_inputs.is_empty()
        || inputs.iter().any(|input| input.binary)
}

/// Store no rename identity when an implicit linker script — one read as an
/// input file, so after the argument hashes were chosen — names files in its
/// SECTIONS (see [`elf_input_names_matter`]).
pub fn veto_rename_for_script(cache: CacheRecorder<'_>, script: Option<&Sections>) {
    if script.is_some() && elf_input_names_matter(script, &[], &[], &[]) {
        bald_input_cache_state::veto_rename(cache);
    }
}

/// Record whether this full link read an implicit linker script whose
/// directives reach the layout or the symbols (SECTIONS, assignments,
/// ASSERT, VERSION, EXTERN, ...). The re-placing patch reads only the
/// command line's options and would keep that script's stale symbols,
/// skip its assertions and ignore its version nodes; it refuses a cache
/// with this mark ([`scripted`]). A format-only script such as glibc's
/// `libc.so` (OUTPUT_FORMAT, GROUP) leaves no mark.
pub fn mark_scripted(cache: Option<&std::path::Path>, scripted: bool) {
    let Some(cache) = cache else { return };
    let path = bald_input_cache_io::side_file(cache, SCRIPTED);
    if scripted {
        bald_input_cache_io::write_side_record(&path, Vec::new());
    } else {
        let _ = std::fs::remove_file(path);
    }
}

/// Whether the cached full link read an implicit script [`mark_scripted`]
/// marked.
pub fn scripted(cache: Option<&std::path::Path>) -> bool {
    cache.is_some_and(|cache| bald_input_cache_io::side_file(cache, SCRIPTED).exists())
}

const SCRIPTED: &str = ".elf-scripted";

/// Whether every direct input a cache hit renamed is one whose name cannot
/// reach the output: a relocatable ELF object or a regular archive. A shared
/// library without `DT_SONAME` is recorded in `DT_NEEDED` by the name it was
/// given, a thin archive finds its members beside itself, and a linker
/// script resolves its entries from its own directory, so a renamed one of
/// those (or anything unreadable) needs a full link. So does an object
/// renamed into or out of the crtbegin/crtend set, whose `.ctors`/`.dtors`
/// are routed by that name.
pub fn renames_are_name_free(verdict: &FastVerdict, root: Option<&std::path::Path>) -> bool {
    let rename = match verdict {
        FastVerdict::Null(plan) => plan.rename.as_ref(),
        FastVerdict::Patch(plan) => plan.cache.rename.as_ref(),
        FastVerdict::Full(_) => None,
    };
    rename.is_none_or(|rename| all_name_free(rename, root))
}

fn all_name_free(rename: &CacheRenamePlan, root: Option<&std::path::Path>) -> bool {
    rename.renamed.iter().all(|(old, path)| rename_is_name_free(old, path, root))
}

/// [`renames_are_name_free`] for the changes that a re-placing patch is made of, which it works out
/// itself. rustc renames its codegen units by the hundred: those are objects by their names.
pub fn changes_are_name_free(changes: &ForeignChanges, root: Option<&std::path::Path>) -> bool {
    let unit = |path: &str| path.ends_with(".rcgu.o");
    changes.cache.rename.as_ref().is_none_or(|rename| {
        (rename.renamed.iter()).all(|(old, path)| unit(old) && unit(path) || rename_is_name_free(old, path, root))
    })
}

/// Whether the direct input `old`, now `path`, is one whose name cannot reach the output (see
/// [`renames_are_name_free`]).
fn rename_is_name_free(old: &str, path: &str, root: Option<&std::path::Path>) -> bool {
    if is_crt_list_file(old) || is_crt_list_file(path) {
        return false;
    }
    first_bytes(path, root).is_some_and(|head| object_or_archive(&head))
}

fn first_bytes(path: &str, root: Option<&std::path::Path>) -> Option<[u8; 18]> {
    let mut head = [0u8; 18];
    let mut file = std::fs::File::open(bald_chroot::resolve(root, std::path::Path::new(path))).ok()?;
    std::io::Read::read_exact(&mut file, &mut head).ok()?;
    Some(head)
}

/// Whether a file that starts with `head` is a relocatable ELF object or a regular archive.
fn object_or_archive(head: &[u8; 18]) -> bool {
    let kind = match head[5] {
        1 => u16::from_le_bytes([head[16], head[17]]),
        _ => u16::from_be_bytes([head[16], head[17]]),
    };
    head.starts_with(b"!<arch>\n") || (head.starts_with(b"\x7fELF") && kind == 1)
}

//! Code generation through libLTO's own C API (llvm-c/lto.h).
//!
//! Apple's linker drives Xcode's libLTO this way, and it is the only route to
//! that library: Xcode ships Apple's LLVM without the headers a resolution
//! helper builds against. Unlike the helper, libLTO resolves symbols itself.
//! The linker names the symbols that must survive and libLTO internalizes the
//! rest; a symbol defined by both bitcode and a native object is not
//! arbitrated before code generation, and every kept symbol stays visible.
//!
//! ThinLTO inputs go through libLTO's parallel, cached ThinLTO generator and
//! full-LTO inputs through one regular LTO generator. Each keeps what the
//! other references, so editing a full-LTO module reuses cached ThinLTO
//! objects. libLTO reads the optimization level from process-global options
//! it parses once, so a process links at one level.

use anyhow::{Context, Result, bail, ensure};
use bald_dynamic_library::library::DynamicLibrary;
use bald_dynamic_library::symbol;
use bald_llvm_lto_core::{
    Generator, LTO_SYMBOL_DEFINITION_MASK, LTO_SYMBOL_DEFINITION_UNDEFINED, LTO_SYMBOL_DEFINITION_WEAKUNDEF, Lib,
    LtoModule, Module, Owned,
};
use bald_llvm_lto_types::{CompileOptions, ModuleMetadata};
use bald_lto_cache_dir::checks::{Checks, digest};
use std::ffi::{CString, c_char, c_int, c_void};
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};

type LtoCodeGen = *mut c_void;
/// Position-independent, which is the only code macOS executes.
const PIC_MODEL_DYNAMIC: u32 = 1;

type SetPic = unsafe extern "C" fn(LtoCodeGen, u32) -> bool;
type AddModule = unsafe extern "C" fn(LtoCodeGen, LtoModule) -> bool;
type Preserve = unsafe extern "C" fn(LtoCodeGen, *const c_char);
type Compile = unsafe extern "C" fn(LtoCodeGen, *mut usize) -> *const c_void;
type ThinAdd = unsafe extern "C" fn(LtoCodeGen, *const c_char, *const u8, c_int);
type ThinSymbol = unsafe extern "C" fn(LtoCodeGen, *const u8, c_int);
type ThinCache = unsafe extern "C" fn(LtoCodeGen, *const c_char);
type ThinCacheSetting = unsafe extern "C" fn(LtoCodeGen, u32);
type ThinProcess = unsafe extern "C" fn(LtoCodeGen);
type ThinCount = unsafe extern "C" fn(LtoCodeGen) -> u32;
type ThinObject = unsafe extern "C" fn(LtoCodeGen, u32) -> ObjectBuffer;

#[repr(C)]
struct ObjectBuffer {
    buffer: *const u8,
    size: usize,
}

/// Compile `modules`, each with its libLTO metadata, to native objects, keeping every symbol in `preserve`.
/// `cache_policy`, in LLVM's `parseCachePruningPolicy` syntax, prunes the
/// ThinLTO cache. With `own_cache` Bald chose that cache, not the command line.
pub fn compile(
    lib: &Lib,
    modules: &[(&[u8], &ModuleMetadata)],
    preserve: &[&[u8]],
    options: CompileOptions<'_>,
    (cache_policy, own_cache): (Option<&str>, bool),
) -> Result<Vec<Vec<u8>>> {
    let operation = bald_llvm_lto_core::runtime::operation();
    let handle = lib.handle();
    set_level(handle, options)?;
    let inspected = modules
        .iter()
        .map(|&(bytes, metadata)| inspect(lib, bytes, metadata, &operation))
        .collect::<Result<Vec<_>>>()?;
    // Separate pipelines cannot agree on which of two definitions prevails,
    // so a name both kinds define sends every module through full LTO, which
    // keeps the first in link order, as the native link would.
    let mut strong = std::collections::HashSet::new();
    for module in &inspected {
        for &index in &module.strong {
            let name = &module.defined[index];
            ensure!(strong.insert(name), "duplicate LLVM symbol: {}", String::from_utf8_lossy(name));
        }
    }
    let mut thin_defined = std::collections::HashMap::<&[u8], usize>::new();
    for name in inspected.iter().filter(|module| module.thin).flat_map(|module| &module.defined) {
        *thin_defined.entry(name.as_slice()).or_default() += 1;
    }
    // A name two ThinLTO modules define is resolved between them: each copy
    // must stay visible until codegen, or the prevailing one is internalized
    // away and the other module's reference goes undefined.
    let shared_thin: Vec<Vec<u8>> =
        thin_defined.iter().filter(|&(_, &count)| count > 1).map(|(name, _)| name.to_vec()).collect();
    // ThinLTO's own liveness does not see that module assembly refers to a
    // name the same module defines, and would drop or rename the definition.
    let mut in_assembly = Vec::new();
    for (&(module, _), inspected) in modules.iter().zip(&inspected).filter(|(_, inspected)| inspected.thin) {
        let mut names = bald_llvm_assembly_symbols::assembly_symbols(module);
        names.retain(|&(_, defined)| !defined);
        if !names.is_empty() {
            let defined: std::collections::HashSet<_> = inspected.defined.iter().map(Vec::as_slice).collect();
            in_assembly
                .extend(names.into_iter().filter(|(name, _)| defined.contains(name)).map(|(name, _)| name.to_vec()));
        }
    }
    let shared = inspected
        .iter()
        .any(|module| !module.thin && module.defined.iter().any(|name| thin_defined.contains_key(name.as_slice())));
    // Full LTO first, then ThinLTO.
    let mut groups: [Group<'_>; 2] = Default::default();
    for (&(module, _), inspected) in modules.iter().zip(inspected) {
        let group = &mut groups[usize::from(inspected.thin && !shared)];
        group.modules.push(module);
        group.undefined.extend(inspected.undefined);
    }
    let [Group { modules: full, undefined: full_undefined }, Group { modules: thin, undefined: thin_undefined }] =
        &groups;
    let keep = |other: &[Vec<u8>]| -> Result<Vec<CString>> {
        let names = preserve.iter().copied().chain(other.iter().map(Vec::as_slice));
        let names = names.map(CString::new).collect::<std::result::Result<_, _>>();
        names.context("an LTO symbol name contains NUL")
    };
    let mut objects = Vec::new();
    // In the order of LLVM's own tasks, which initializers run in.
    if !full.is_empty() {
        objects.extend(compile_full(lib, handle, full, &keep(thin_undefined)?, options)?);
    }
    if !thin.is_empty() {
        let keep = keep(full_undefined)?;
        let mut cross = thin_undefined.clone();
        cross.extend(shared_thin);
        cross.extend(in_assembly);
        let compile =
            |cache: Option<&Path>| compile_thin(lib, handle, thin, (&keep, &cross), options, (cache, cache_policy));
        let cache = options.cache_dir.map(|directory| cache_path(lib, directory, options)).transpose();
        objects.extend(if own_cache {
            checked(&cache.unwrap_or(None), thin, compile)
        } else {
            compile(cache?.as_deref())
        }?);
    }
    Ok(objects)
}

/// Apply the request's `-O` level, which libLTO reads when it creates a
/// generator. Its options are parsed once per process, so the level cannot
/// change afterwards; without a request libLTO keeps its defaults.
fn set_level(handle: &DynamicLibrary, options: CompileOptions<'_>) -> Result<()> {
    type Set = unsafe extern "C" fn(*const *const c_char, c_int);
    static LEVEL: bald_par::Mutex<Option<String>> = bald_par::Mutex::new(None);
    let Some(level) = options.backend.iter().rfind(|arg| matches!(arg.as_str(), "-O0" | "-O1" | "-O2" | "-O3")) else {
        return Ok(());
    };
    // Looked up before taking the lock: the library handle stays on this thread.
    let set_options = symbol!(handle, "lto_set_debug_options", Set);
    LEVEL.with(|set| {
        match set.as_deref() {
            Some(previous) if previous == level => return Ok(()),
            Some(previous) => bail!("libLTO already optimizes this process at {previous}; it cannot switch to {level}"),
            None => {}
        }
        let argument = CString::new(level.as_str())?;
        // SAFETY: libLTO parses the one terminated argument during the call.
        unsafe { set_options(&argument.as_ptr(), 1) };
        *set = Some(level.clone());
        Ok(())
    })
}

/// Modules sharing a pipeline, and the names they need.
#[derive(Default)]
struct Group<'a> {
    modules: Vec<&'a [u8]>,
    undefined: Vec<Vec<u8>>,
}

struct Inspected {
    thin: bool,
    /// Non-internal names the module defines, and the names it needs.
    defined: Vec<Vec<u8>>,
    strong: Vec<usize>,
    undefined: Vec<Vec<u8>>,
}

fn inspect(lib: &Lib, bytes: &[u8], metadata: &ModuleMetadata, turn: &bald_par::Turn<'static>) -> Result<Inspected> {
    const SCOPE_MASK: u32 = 0x3800;
    const SCOPE_INTERNAL: u32 = 0x800;
    // Parsing a module once more only to learn this is slow in a large link.
    let thin = match bald_llvm_irsymtab::bitstream::is_thin(bytes) {
        Ok(thin) => thin,
        Err(_) => Module::parse_metadata_within(lib, bytes, turn)?.is_thin()?,
    };
    let mut inspected = Inspected { thin, defined: Vec::new(), strong: Vec::new(), undefined: Vec::new() };
    for &(ref name, flags) in &metadata.symbols {
        let text = name.to_vec();
        match flags & LTO_SYMBOL_DEFINITION_MASK {
            LTO_SYMBOL_DEFINITION_UNDEFINED | LTO_SYMBOL_DEFINITION_WEAKUNDEF => inspected.undefined.push(text),
            _ if flags & SCOPE_MASK != SCOPE_INTERNAL => {
                if flags & LTO_SYMBOL_DEFINITION_MASK == 0x100 {
                    inspected.strong.push(inspected.defined.len());
                }
                inspected.defined.push(text);
            }
            _ => {}
        }
    }
    Ok(inspected)
}

type DiagnosticHandler = unsafe extern "C" fn(u32, *const c_char, *mut c_void);
type SetDiagnostic = unsafe extern "C" fn(LtoCodeGen, DiagnosticHandler, *mut c_void);

struct Diagnostics(bald_par::Mutex<Vec<String>>);

unsafe extern "C" fn diagnostic(severity: u32, message: *const c_char, context: *mut c_void) {
    if message.is_null() || context.is_null() {
        return;
    }
    // SAFETY: the live generator borrows both pointers until its disposal.
    let (message, diagnostics) =
        unsafe { (std::ffi::CStr::from_ptr(message).to_string_lossy(), &*context.cast::<Diagnostics>()) };
    if severity == 0 {
        let message = message.into_owned();
        diagnostics.0.with(|errors| errors.push(message));
    } else {
        use std::io::Write;
        let _ = writeln!(std::io::stderr(), "LTO: {message}");
    }
}

fn compile_full(
    lib: &Lib,
    handle: &DynamicLibrary,
    modules: &[&[u8]],
    preserve: &[CString],
    options: CompileOptions<'_>,
) -> Result<Vec<Vec<u8>>> {
    let set_pic = symbol!(handle, "lto_codegen_set_pic_model", SetPic);
    let add = symbol!(handle, "lto_codegen_add_module", AddModule);
    let keep = symbol!(handle, "lto_codegen_add_must_preserve_symbol", Preserve);
    let compile = symbol!(handle, "lto_codegen_compile", Compile);
    let set_diagnostic = symbol!(handle, "lto_codegen_set_diagnostic_handler", SetDiagnostic);
    let diagnostics = Diagnostics(bald_par::Mutex::new(Vec::new()));
    // Its own LLVM context: libLTO leaves the shared one's diagnostic handler
    // pointing at a disposed generator, which the next link's parse would call.
    // Never disposed of: libLTO frees that context before the linker of the
    // modules, whose map of C++ classes' debug information points into it.
    let generator = &*ManuallyDrop::new(Owned::generator(lib, Generator::PrivateContext)?);
    set_cpu::<false>(handle, generator.raw(), options)?;
    // SAFETY: the state outlives the generator and synchronizes callback threads.
    unsafe { set_diagnostic(generator.raw(), diagnostic, (&diagnostics as *const Diagnostics).cast_mut().cast()) };
    let parsed = generator.modules(lib, modules);
    let errors = diagnostics.0.with(std::mem::take);
    ensure!(errors.is_empty(), "libLTO could not read a bitcode module: {}", errors.join("\n"));
    let parsed = parsed?;
    // SAFETY: the generator and every module are live; libLTO copies the
    // preserved names, and its bool results report failure.
    unsafe {
        if set_pic(generator.raw(), PIC_MODEL_DYNAMIC) {
            bail!("libLTO rejected the PIC model: {}", lib.err());
        }
        for module in &parsed {
            if add(generator.raw(), module.raw()) {
                bail!("libLTO rejected a bitcode module: {}", lib.err());
            }
        }
        for name in preserve {
            keep(generator.raw(), name.as_ptr());
        }
        let mut len = 0usize;
        let buffer = compile(generator.raw(), &mut len);
        let errors = diagnostics.0.with(std::mem::take);
        ensure!(errors.is_empty(), "LTO code generation failed: {}", errors.join("\n"));
        ensure!(!buffer.is_null(), "LTO code generation failed: {}", lib.err());
        // The buffer belongs to the generator; copy it before disposal.
        Ok(vec![std::slice::from_raw_parts(buffer.cast::<u8>(), len).to_vec()])
    }
}

/// `compile` with the cache Bald chose: use no object of a damaged entry, and
/// no cache at all where the disk has no room for it.
fn checked(
    cache: &Option<PathBuf>,
    modules: &[&[u8]],
    compile: impl Fn(Option<&Path>) -> Result<Vec<Vec<u8>>>,
) -> Result<Vec<Vec<u8>>> {
    let bitcode = modules.iter().map(|module| module.len() as u64).sum();
    if let Some(cache) = cache.as_deref().filter(|cache| bald_lto_cache_dir::has_room(cache, bitcode)) {
        let mut checks = Checks::open(cache);
        // The second time compiles what a removed entry held.
        for _ in 0..2 {
            let objects = compile(Some(cache))?;
            if checks.settle(&objects.iter().map(|object| digest(object)).collect::<Vec<_>>()) {
                return Ok(objects);
            }
        }
    }
    compile(None)
}

fn compile_thin(
    lib: &Lib,
    handle: &DynamicLibrary,
    modules: &[&[u8]],
    (preserve, cross_references): (&[CString], &[Vec<u8>]),
    options: CompileOptions<'_>,
    (cache, cache_policy): (Option<&Path>, Option<&str>),
) -> Result<Vec<Vec<u8>>> {
    if bald_execution::maximum().is_some() {
        return Err(bald_error::unsupported(
            "libLTO's ThinLTO C API cannot enforce a library thread limit; use a matching LLVM helper",
        ));
    }
    modules.iter().try_for_each(|module| bald_llvm_irsymtab_check::check(module))?;
    let pruning = cache_policy.map(pruning).transpose()?.unwrap_or_default();
    let set_pic = symbol!(handle, "thinlto_codegen_set_pic_model", SetPic);
    let add = symbol!(handle, "thinlto_codegen_add_module", ThinAdd);
    let keep = symbol!(handle, "thinlto_codegen_add_must_preserve_symbol", ThinSymbol);
    let cross = symbol!(handle, "thinlto_codegen_add_cross_referenced_symbol", ThinSymbol);
    let set_cache = symbol!(handle, "thinlto_codegen_set_cache_dir", ThinCache);
    let process = symbol!(handle, "thinlto_codegen_process", ThinProcess);
    let count = symbol!(handle, "thinlto_module_get_num_objects", ThinCount);
    let object = symbol!(handle, "thinlto_module_get_object", ThinObject);
    let identifiers: Vec<CString> = (0..modules.len())
        .map(|index| CString::new(format!("bald-module-{index}")))
        .collect::<std::result::Result<_, _>>()?;
    let cache = cache.map(|path| CString::new(path.as_os_str().as_encoded_bytes())).transpose()?;
    let generator = Owned::generator(lib, Generator::Thin)?;
    set_cpu::<true>(handle, generator.raw(), options)?;
    let length = |bytes: &[u8]| c_int::try_from(bytes.len()).context("ThinLTO input too large");
    // SAFETY: the generator is live; libLTO borrows the module buffers and
    // identifiers, which outlive it, and copies names and the cache path.
    unsafe {
        if set_pic(generator.raw(), PIC_MODEL_DYNAMIC) {
            bail!("libLTO rejected the ThinLTO PIC model: {}", lib.err());
        }
        if let Some(cache) = &cache {
            set_cache(generator.raw(), cache.as_ptr());
            let Pruning { interval, expiration, percent, bytes, files } = pruning;
            macro_rules! set {
                ($value:expr, $name:literal) => {
                    if let Some(value) = $value {
                        symbol!(handle, $name, ThinCacheSetting)(generator.raw(), value);
                    }
                };
            }
            set!(interval, "thinlto_codegen_set_cache_pruning_interval");
            set!(expiration, "thinlto_codegen_set_cache_entry_expiration");
            set!(percent, "thinlto_codegen_set_final_cache_size_relative_to_available_space");
            set!(bytes, "thinlto_codegen_set_cache_size_bytes");
            set!(files, "thinlto_codegen_set_cache_size_files");
        }
        for (module, identifier) in modules.iter().zip(&identifiers) {
            add(generator.raw(), identifier.as_ptr(), module.as_ptr(), length(module)?);
        }
        for name in preserve {
            let name = name.as_bytes();
            keep(generator.raw(), name.as_ptr(), length(name)?);
        }
        for name in cross_references {
            cross(generator.raw(), name.as_ptr(), length(name)?);
        }
        process(generator.raw());
        let mut objects = Vec::new();
        for index in 0..count(generator.raw()) {
            let buffer = object(generator.raw(), index);
            // A module whose every definition was dropped yields no object.
            if !buffer.buffer.is_null() && buffer.size != 0 {
                objects.push(std::slice::from_raw_parts(buffer.buffer, buffer.size).to_vec());
            }
        }
        ensure!(!objects.is_empty(), "ThinLTO produced no objects: {}", lib.err());
        Ok(objects)
    }
}

/// What a cache policy (`key=value` pairs joined by `:`, as LLVM's
/// `parseCachePruningPolicy` reads them) asks of libLTO's ThinLTO cache.
#[derive(Default)]
struct Pruning {
    interval: Option<u32>,
    expiration: Option<u32>,
    percent: Option<u32>,
    bytes: Option<u32>,
    files: Option<u32>,
}

fn pruning(policy: &str) -> Result<Pruning> {
    // Radix 0, as LLVM's `getAsInteger` reads the policy (`0x10`, octal
    // `010`), saturated to the 32 bits libLTO's setters take.
    let number = |text: &str| -> Result<u32> {
        let (digits, radix) = match text.as_bytes() {
            [b'0', b'x' | b'X', ..] => (&text[2..], 16),
            [b'0', b'b' | b'B', ..] => (&text[2..], 2),
            [b'0', b'o', ..] => (&text[2..], 8),
            [b'0', b'0'..=b'9', ..] => (&text[1..], 8),
            _ => (text, 10),
        };
        (!digits.starts_with('+'))
            .then(|| u64::from_str_radix(digits, radix).ok())
            .flatten()
            .map(|value| u32::try_from(value).unwrap_or(u32::MAX))
            .with_context(|| format!("cache policy {policy}: '{text}' is not a number libLTO takes"))
    };
    let mut pruning = Pruning::default();
    for pair in policy.split(':').filter(|pair| !pair.is_empty()) {
        let (key, value) = pair.split_once('=').unwrap_or((pair, ""));
        let seconds = || -> Result<u32> {
            let (digits, unit) = value.split_at(value.len().saturating_sub(1));
            let scale = match unit {
                "s" => 1,
                "m" => 60,
                "h" => 3600,
                _ => bail!("cache policy {policy}: '{value}' must end with one of 's', 'm' or 'h'"),
            };
            Ok(number(digits)?.saturating_mul(scale))
        };
        match key {
            "prune_interval" => pruning.interval = Some(seconds()?.min(i32::MAX as u32)),
            "prune_after" => pruning.expiration = Some(seconds()?),
            "cache_size" => pruning.percent = Some(number(value.strip_suffix('%').unwrap_or(value))?),
            "cache_size_bytes" => {
                let (digits, scale) = match value.char_indices().last() {
                    Some((at, 'k' | 'K')) => (&value[..at], 1 << 10),
                    Some((at, 'm' | 'M')) => (&value[..at], 1 << 20),
                    Some((at, 'g' | 'G')) => (&value[..at], 1 << 30),
                    _ => (value, 1),
                };
                pruning.bytes = Some(number(digits)?.saturating_mul(scale));
            }
            "cache_size_files" => pruning.files = Some(number(value)?),
            _ => bail!("cache policy {policy}: unknown key '{key}'"),
        }
    }
    Ok(pruning)
}

/// libLTO's cache keys omit some backend options, and the resolution
/// helper's entries must never be read back as libLTO's. Namespace the
/// directory by this runtime and the backend arguments.
fn cache_path(lib: &Lib, directory: &std::path::Path, options: CompileOptions<'_>) -> Result<PathBuf> {
    let mut key = lib.runtime().version().as_bytes().to_vec();
    for option in options.backend {
        key.push(0);
        key.extend_from_slice(option.as_bytes());
    }
    let digest: String = bald_sha256::sha256(&key).iter().map(|byte| format!("{byte:02x}")).collect();
    let path = directory.join(format!("bald-liblto-{digest}"));
    std::fs::create_dir_all(&path).with_context(|| format!("creating ThinLTO cache {}", path.display()))?;
    Ok(path)
}

/// CPU selection is per generator; it need not mutate libLTO's global options.
fn set_cpu<const THIN: bool>(
    handle: &DynamicLibrary,
    generator: LtoCodeGen,
    options: CompileOptions<'_>,
) -> Result<()> {
    let Some(cpu) = options.backend.iter().rev().find_map(|arg| arg.strip_prefix("-mcpu=")) else {
        return Ok(());
    };
    let cpu = CString::new(cpu).context("LTO CPU name contains NUL")?;
    type SetCpu = unsafe extern "C" fn(LtoCodeGen, *const c_char);
    let set = if THIN {
        symbol!(handle, "thinlto_codegen_set_cpu", SetCpu)
    } else {
        symbol!(handle, "lto_codegen_set_cpu", SetCpu)
    };
    // SAFETY: the live generator borrows the CPU only during this call.
    unsafe { set(generator, cpu.as_ptr()) };
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::pruning;

    #[test]
    fn cache_policies_become_liblto_pruning_settings() {
        let settings = pruning("prune_interval=87600h:prune_after=2m:cache_size=50%").unwrap();
        assert_eq!(settings.interval, Some(87600 * 3600));
        assert_eq!(settings.expiration, Some(120));
        assert_eq!(settings.percent, Some(50));
        let settings = pruning("cache_size_bytes=4k:cache_size_files=3").unwrap();
        assert_eq!((settings.bytes, settings.files), (Some(4096), Some(3)));
        // LLVM's radix 0, and sizes past 32 bits saturate.
        let settings = pruning("cache_size_files=010:prune_after=0x10s").unwrap();
        assert_eq!((settings.files, settings.expiration), (Some(8), Some(16)));
        let settings = pruning("cache_size_bytes=8589934592").unwrap();
        assert_eq!(settings.bytes, Some(u32::MAX));
        assert!(pruning("prune_after=5d").is_err());
        assert!(pruning("bogus=1").is_err());
    }
}

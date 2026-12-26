//! Compact requests for the in-process LTO adapter (not subprocess IPC). Little-endian integers and length-prefixed byte
//! strings; no native padding, alignment assumptions, pointer serialization or
//! per-symbol textual conversion. Rust validates and decodes before the C boundary.
#![forbid(unsafe_code)]
pub mod decode;
use anyhow::{Context, Result, ensure};
use bald_error::implementation::integer_context as int_context;
use bald_llvm_lto_types::Resolutions;
use std::{borrow::Cow, path::Path};
pub(crate) const MAGIC: &[u8; 8] = b"BLDLTO\0\0";
pub const PROCESS_LIFETIME: u32 = 2;
pub const PIC: u32 = 4;
pub const PRESERVE_RELOCATION_MODEL: u32 = 32768;
pub const DISABLE_VERIFY: u32 = 8;
pub const DEBUG_PASS_MANAGER: u32 = 16;
pub const INDEX_ONLY: u32 = 32;
pub const EMIT_INDEXES: u32 = 64;
pub const EMIT_IMPORTS: u32 = 128;
pub const NATIVE: u32 = 256;
/// The native interposable list denotes linker-redefined symbols.
pub const LINKER_REDEFINED: u32 = 65536;
/// Selected native definitions prevail over weak IR definitions.
pub const NATIVE_PREVAILING: u32 = 262144;
/// Each task's optimized bitcode, or assembly, instead of its object.
pub const EMIT_LLVM: u32 = 512;
pub const EMIT_ASM: u32 = 1024;
/// Keep the first strong native IR definition when duplicates are permitted.
pub const FORCE_MULTIPLE: u32 = 2048;
/// Save Mach-O native objects under their original LLVM task numbers.
pub const SAVE_MACHO_OBJECTS: u32 = 16384;
/// Keep Wasm saved stages in private directories until image publication.
pub const STAGE_WASM_TEMPS: u32 = 131072;
/// The thread field caps the backend default strategy (zero means uncapped).
pub const BACKEND_DEFAULT_THREADS: u32 = 524288;
pub const NO_PGO_WARN_MISMATCH: u32 = 1 << 20;
pub const REGULAR_OBJECT: u32 = 1 << 22;
pub const CACHE_PROFILE_NAMESPACE: u32 = 1 << 21;
pub const CS_PROFILE_GENERATE: u32 = 8192;
/// Generate Wasm code with atomics and bulk memory, which keep variables thread-local.
pub const WASM_THREADS: u32 = 1 << 23;
/// Generate Wasm exception handling, unless `-mllvm -wasm-enable-eh` decides.
pub const WASM_EXCEPTIONS: u32 = 1 << 24;
/// Check each entry of the ThinLTO cache, and compile what it cannot serve or
/// keep.
pub const OWN_CACHE: u32 = 1 << 25;
pub const STRING_COUNT: usize = 13;
const DISCARDED_COMDATS: u32 = 4096;
/// Single wire order for encoded text and decoded byte slices.
macro_rules! string_slots {
    ($($slot:ident),+) => {
        #[derive(Clone, Copy, Default)]
        pub struct Strings<T> {
            $(pub $slot: T),+
        }
        impl<T> Strings<T> {
            pub fn from_wire([$($slot),+]: [T; STRING_COUNT]) -> Self {
                Self { $($slot),+ }
            }
            pub fn into_wire(self) -> [T; STRING_COUNT] {
                [$(self.$slot),+]
            }
        }
    };
}
string_slots!(
    temps,
    linked_objects,
    cache,
    cache_policy,
    old_prefix,
    new_prefix,
    native_prefix,
    suffix_replace,
    dwo_dir,
    save_temps_stages,
    sample_profile,
    cs_profile,
    native_object
);

#[derive(Clone, Copy)]
#[repr(transparent)]
struct IrLevel(u32);
#[derive(Clone, Copy)]
#[repr(transparent)]
struct CodegenLevel(u32);
#[derive(Clone, Copy)]
pub struct Settings {
    flags: u32,
    opt: IrLevel,
    cgo: CodegenLevel,
    threads: u32,
    partitions: std::num::NonZeroU32,
}
impl Settings {
    pub fn checked([flags, opt, cgo, threads, partitions]: [u32; 5]) -> Result<Self> {
        const MASK: u32 = 254
            | NATIVE
            | DISCARDED_COMDATS
            | EMIT_LLVM
            | EMIT_ASM
            | FORCE_MULTIPLE
            | SAVE_MACHO_OBJECTS
            | STAGE_WASM_TEMPS
            | BACKEND_DEFAULT_THREADS
            | NO_PGO_WARN_MISMATCH
            | CACHE_PROFILE_NAMESPACE
            | REGULAR_OBJECT
            | WASM_THREADS
            | WASM_EXCEPTIONS
            | OWN_CACHE
            | CS_PROFILE_GENERATE
            | PRESERVE_RELOCATION_MODEL
            | NATIVE_PREVAILING
            | LINKER_REDEFINED;
        ensure!(flags & !MASK == 0 && opt <= 3 && cgo <= 3, "invalid LTO request settings");
        let partitions = std::num::NonZeroU32::new(partitions).context("invalid LTO request settings")?;
        // LLVM counts threads in an `int`: from 2^31 up it would start none,
        // and its ThinLTO backend would wait for ever.
        let threads = threads.min(i32::MAX as u32);
        Ok(Self { flags, opt: IrLevel(opt), cgo: CodegenLevel(cgo), threads, partitions })
    }
    pub fn flags(self) -> u32 {
        self.flags
    }
    pub fn for_probe(mut self, clear: u32) -> Self {
        self.flags &= !clear;
        self.partitions = std::num::NonZeroU32::MIN;
        self
    }
    /// The same without optimization, for what no optimization changes.
    pub fn unoptimized(mut self) -> Self {
        (self.opt, self.cgo) = (IrLevel(0), CodegenLevel(0));
        self
    }
    pub fn words(self) -> [u32; 5] {
        [self.flags, self.opt.0, self.cgo.0, self.threads, self.partitions.get()]
    }
}
#[derive(Default)]
pub struct Config<'a> {
    pub discarded_comdats: &'a [(usize, Vec<u8>)],
    pub flags: u32,
    pub opt: u32,
    pub cgo: u32,
    pub threads: u32,
    pub partitions: u32,
    pub strings: Strings<&'a str>,
    pub skipped: &'a [String],
    pub visible: &'a [String],
    pub interposable: &'a [String],
    pub native: Option<&'a [String]>,
}
pub struct Module<'a> {
    pub identifier: Cow<'a, str>,
    pub symbols: &'a Resolutions,
}
fn count(out: &mut Vec<u8>, n: usize) -> Result<()> {
    out.extend_from_slice(
        &u32::try_from(n).map_err(|e| int_context(e, "LTO protocol length exceeds u32"))?.to_le_bytes(),
    );
    Ok(())
}
fn bytes(out: &mut Vec<u8>, data: &[u8]) -> Result<()> {
    count(out, data.len())?;
    out.extend_from_slice(data);
    Ok(())
}
pub fn path(path: &Path) -> Result<&str> {
    path.to_str().context("LTO protocol path is not UTF-8")
}
pub fn encode(config: &Config<'_>, modules: &[Module<'_>]) -> Result<Vec<u8>> {
    encode_modules(
        config,
        modules.iter().map(|module| {
            Ok(Module { identifier: Cow::Borrowed(module.identifier.as_ref()), symbols: module.symbols })
        }),
    )
}

/// Encode each transformed identifier immediately, without staging a second module list.
pub fn encode_modules<'a>(
    config: &Config<'_>,
    modules: impl ExactSizeIterator<Item = Result<Module<'a>>>,
) -> Result<Vec<u8>> {
    ensure!(config.flags & (NATIVE | DISCARDED_COMDATS) == 0, "invalid LTO flags");
    let settings = Settings::checked([
        config.flags
            | if config.native.is_some() { NATIVE } else { 0 }
            | if config.discarded_comdats.is_empty() { 0 } else { DISCARDED_COMDATS },
        config.opt,
        config.cgo,
        config.threads,
        config.partitions,
    ])?;
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    for n in settings.words() {
        out.extend_from_slice(&n.to_le_bytes());
    }
    for value in config.strings.into_wire() {
        bytes(&mut out, value.as_bytes())?;
    }
    for values in [config.skipped, config.native.unwrap_or(&[]), config.visible, config.interposable] {
        count(&mut out, values.len())?;
        for value in values {
            bytes(&mut out, value.as_bytes())?;
        }
    }
    let module_count = modules.len();
    count(&mut out, module_count)?;
    for m in modules {
        let m = m?;
        bytes(&mut out, m.identifier.as_bytes())?;
        match m.symbols {
            Resolutions::Named(values) => {
                out.push(0);
                count(&mut out, values.len())?;
                for (name, &bits) in values {
                    ensure!(bits <= 31, "invalid LTO resolution bits");
                    bytes(&mut out, name.as_bytes())?;
                    out.push(bits);
                }
            }
            Resolutions::Ordered(values) => {
                ensure!(values.iter().all(|&b| b <= 31), "invalid LTO resolution bits");
                out.push(1);
                bytes(&mut out, values)?;
            }
        }
    }
    if !config.discarded_comdats.is_empty() {
        count(&mut out, config.discarded_comdats.len())?;
    }
    for (module, name) in config.discarded_comdats {
        ensure!(*module < module_count, "invalid discarded COMDAT module");
        count(&mut out, *module)?;
        bytes(&mut out, name)?;
    }
    Ok(out)
}

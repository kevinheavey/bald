/// Keep LLVM task numbers through all paths which name files by task.
pub type Tasks = BTreeMap<bald_llvm_lto_types::TaskId, Vec<u8>>;
mod abi;
mod comdat;
mod inputs;
use bald_llvm_lto_policy::{native, resolution};
mod orchestration;
use anyhow::{Result, ensure};
use bald_dynamic_library::library::DynamicLibrary;
use bald_llvm_lto_output as outputs;
use bald_llvm_lto_types::Module;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{CStr, c_char, c_void},
    io::Write,
    path::{Path, PathBuf},
};

/// The helper's request ABI (`BALD_LTO_ABI_VERSION` in adapter/abi.h).
const ABI_VERSION: u32 = 8;

#[repr(C)]
struct Bytes {
    data: *const c_char,
    size: usize,
}
impl From<&[u8]> for Bytes {
    fn from(bytes: &[u8]) -> Self {
        Self { data: bytes.as_ptr().cast(), size: bytes.len() }
    }
}
pub struct Probe<'a> {
    pub module: usize,
    pub bytes: &'a [u8],
    groups: &'a [native::Group<'static>],
    choices: std::cell::RefCell<Vec<(Vec<u8>, bool)>>,
}
impl Probe<'_> {
    /// Actual IR COMDAT identities, excluding sections invented by codegen.
    pub fn comdats(&self) -> impl Iterator<Item = &[u8]> {
        self.groups.iter().map(|group| group.name.as_ref())
    }
    /// Preserve this selected group's definition across separate LTO tasks.
    pub fn preserve_comdat(&self, name: &[u8]) {
        self.choices.borrow_mut().push((name.to_vec(), true));
    }
    /// Select this copy without making its members visible outside LTO.
    pub fn select_comdat(&self, name: &[u8]) {
        self.choices.borrow_mut().push((name.to_vec(), false));
    }
}
pub type Select<'a> = dyn FnMut(&[Probe<'_>]) -> Result<Vec<(usize, Vec<u8>)>> + 'a;
type EmitObject = unsafe extern "C" fn(*mut c_void, u32, *const c_char, usize);
type Emit = unsafe extern "C" fn(*mut c_void, u32, *const c_char, usize);
/// A wire request and the bitcode slice its resolutions describe.
/// Identifier rewriting affects only wire names, never the source of the bitcode.
///
/// ```compile_fail,E0061
/// fn mismatch(compiler: &bald_llvm_lto_bridge::Compiler, job: bald_llvm_lto_bridge::EncodedRequest<'_>,
///             foreign: &[bald_llvm_lto_types::Module<'_>]) {
///     let _ = compiler.run(job, foreign);
/// }
/// ```
pub struct EncodedRequest<'a> {
    payload: Vec<u8>,
    modules: &'a [Module<'a>],
}
impl<'a> EncodedRequest<'a> {
    pub fn new(
        config: &bald_lto_request::Config<'_>,
        modules: &'a [Module<'a>],
        identifier: impl Fn(&'a str) -> Result<std::borrow::Cow<'a, str>>,
    ) -> Result<Self> {
        let payload = bald_lto_request::encode_modules(
            config,
            modules.iter().map(|module| {
                Ok(bald_lto_request::Module {
                    identifier: identifier(module.identifier)?,
                    symbols: &module.resolutions,
                })
            }),
        )?;
        Ok(Self { payload, modules })
    }
}

pub struct Compiler {
    _library: DynamicLibrary,
    path: PathBuf,
    runtime_image: PathBuf,
    fingerprints: std::cell::OnceCell<[[u8; 32]; 2]>,
    create: abi::Create,
    destroy: abi::Destroy,
    inspect: abi::Inspect,
    discard: abi::Discard,
    run: abi::Run,
    skip_index: abi::SkipIndex,
}
impl Compiler {
    pub fn open(path: &Path, runtime: &bald_llvm_lto_core::runtime::Runtime) -> Result<Self> {
        let _operation = bald_llvm_lto_core::runtime::operation()?;
        let version = runtime.version();
        let library = DynamicLibrary::open(path)?;
        type Version = unsafe extern "C" fn() -> *const c_char;
        let get = bald_dynamic_library::symbol!(&library, "bald_lto_version", Version);
        // SAFETY: this ABI returns a static C string owned by the live library.
        let actual = unsafe { get() };
        ensure!(!actual.is_null(), "null LLVM helper version");
        let actual = unsafe { CStr::from_ptr(actual) }.to_str()?;
        if version != format!("LLVM version {actual}") {
            return Err(bald_llvm_lto_core::runtime::HelperMismatch(format!(
                "LLVM helper {actual} does not match libLTO ({version})"
            ))
            .into());
        }
        // A helper of another request ABI would misread what is asked of it.
        type AbiVersion = unsafe extern "C" fn() -> u32;
        // SAFETY: a lookup in the live library; the symbol is checked below.
        let abi = unsafe { library.symbol(c"bald_lto_abi_version".as_ptr()) };
        // SAFETY: bald_lto_abi_version takes nothing and returns a u32.
        let abi = (!abi.is_null()).then(|| unsafe { std::mem::transmute::<*mut c_void, AbiVersion>(abi)() });
        if abi != Some(ABI_VERSION) {
            let found = abi.map_or_else(|| "no request ABI".to_owned(), |abi| format!("request ABI {abi}"));
            return Err(bald_llvm_lto_core::runtime::HelperMismatch(format!(
                "LLVM helper {} speaks {found}, not {ABI_VERSION}; rebuild it with this Bald",
                path.display()
            ))
            .into());
        }
        runtime.check_helper(&library)?;
        bald_llvm_lto_core::runtime::keep_loaded(path)?;
        Ok(Self {
            runtime_image: runtime.image().to_owned(),
            fingerprints: Default::default(),
            create: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_create", abi::Create),
            destroy: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_destroy", abi::Destroy),
            inspect: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_inspect", abi::Inspect),
            discard: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_discard", abi::Discard),
            skip_index: bald_dynamic_library::symbol!(&library, "bald_lto_skip_index", abi::SkipIndex),
            run: bald_dynamic_library::symbol!(&library, "bald_lto_run_configured", abi::Run),
            _library: library,
            path: path.to_owned(),
        })
    }
    /// Compute expensive library fingerprints once per compiler, and only when
    /// caching is enabled. Archive-selection rounds reuse the same compiler.
    pub fn cache_fingerprints(&self) -> Result<[[u8; 32]; 2]> {
        if let Some(value) = self.fingerprints.get() {
            return Ok(*value);
        }
        let helper = bald_sha256::sha256(&std::fs::read(&self.path)?);
        let runtime = bald_sha256::sha256(&std::fs::read(&self.runtime_image)?);
        let value = [helper, runtime];
        let _ = self.fingerprints.set(value);
        Ok(value)
    }
    pub fn path(&self) -> &Path {
        &self.path
    }
    /// LLVM must already be configured through the same Session/libLTO runtime.
    pub fn run(&self, request: EncodedRequest<'_>) -> Result<Vec<Vec<u8>>> {
        self.run_selected(request, None)
    }
    pub fn run_selected<'a>(
        &self,
        request: EncodedRequest<'_>,
        select: Option<&'a mut Select<'a>>,
    ) -> Result<Vec<Vec<u8>>> {
        Ok(self.run_tasks(request, select)?.into_values().collect())
    }
    pub fn run_tasks<'a>(&self, request: EncodedRequest<'_>, select: Option<&'a mut Select<'a>>) -> Result<Tasks> {
        let _operation = bald_llvm_lto_core::runtime::operation()?;
        let decoded = bald_lto_request::decode::decode(&request.payload)?;
        orchestration::Batch::new(&decoded, request.modules)?.compile(self, select)
    }
}
#[derive(Default)]
struct Output {
    suppress_pgo_mismatch: bool,
    objects: Vec<Vec<u8>>,
    tasks: Tasks,
    files: Vec<native::File<'static>>,
    error: Vec<u8>,
    indexed: BTreeSet<Vec<u8>>,
    linked: Option<std::fs::File>,
    /// Emitted tasks' original module names.
    names: BTreeMap<bald_llvm_lto_types::TaskId, Vec<u8>>,
}
unsafe extern "C" fn emit(context: *mut c_void, kind: u32, data: *const c_char, len: usize) {
    // SAFETY: C++ serializes callbacks, joins its workers before returning,
    // and supplies a unique Output and readable bytes for each call.
    let output = unsafe { &mut *context.cast::<Output>() };
    let bytes = if len == 0 { &[] } else { unsafe { std::slice::from_raw_parts(data.cast(), len) } };
    match kind {
        0 => output.objects.push(bytes.to_vec()),
        1 => output.error.extend_from_slice(bytes),
        2 => {
            output.indexed.insert(bytes.to_vec());
        }
        3..=6 => {
            // ABI-compatible helpers built before the per-link setting can
            // still emit the profile hash-mismatch diagnostic.
            if kind == 4
                && output.suppress_pgo_mismatch
                && bytes
                    .windows(b"function control flow change detected (hash mismatch)".len())
                    .any(|message| message == b"function control flow change detected (hash mismatch)")
            {
                return;
            }
            let mut stderr = std::io::stderr().lock();
            if kind == 4 {
                let _ = stderr.write_all(b"warning: ");
            }
            let _ = stderr.write_all(bytes);
            let _ = stderr.write_all(b"\n");
            if kind == 3 {
                output.error.extend_from_slice(bytes);
            }
        }
        7 => {
            let result = output
                .linked
                .as_mut()
                .ok_or_else(|| std::io::Error::other("missing linked-object file"))
                .and_then(|file| file.write_all(bytes));
            if let Err(error) = result {
                output.error.extend_from_slice(error.to_string().as_bytes());
            }
        }
        8 => match bytes.iter().position(|&byte| byte == 0).and_then(|at| {
            let task = std::str::from_utf8(&bytes[..at]).ok()?.parse().ok()?;
            Some((task, bytes[at + 1..].to_vec()))
        }) {
            Some((task, name)) => {
                output.names.insert(bald_llvm_lto_types::TaskId(task), name);
            }
            None => output.error.extend_from_slice(b"invalid emitted task name"),
        },
        _ => output.error.extend_from_slice(b"invalid LLVM callback kind"),
    }
}
unsafe extern "C" fn emit_object(context: *mut c_void, task: u32, data: *const c_char, len: usize) {
    // SAFETY: LLVM serializes all callbacks using the same mutex, retains the
    // bytes through this call, and joins workers before returning to Rust.
    let output = unsafe { &mut *context.cast::<Output>() };
    if len == 0 {
        return;
    }
    let bytes = unsafe { std::slice::from_raw_parts(data.cast(), len) };
    // Tasks may complete out of order; cached and freshly compiled objects use
    // the same task IDs. Preserve LLVM's task order when returning the result.
    output.tasks.insert(bald_llvm_lto_types::TaskId(task), bytes.to_vec());
}
impl Output {
    fn context(&mut self) -> *mut c_void {
        (self as *mut Self).cast()
    }
    fn check(&self, status: u32) -> Result<()> {
        ensure!(status == 0 && self.error.is_empty(), "LLVM helper failed: {}", String::from_utf8_lossy(&self.error));
        Ok(())
    }
}

#[cfg(test)]
mod collection_tests;

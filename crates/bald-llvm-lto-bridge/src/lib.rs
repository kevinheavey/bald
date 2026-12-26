/// Keep LLVM task numbers through all paths which name files by task.
pub type Tasks = BTreeMap<bald_llvm_lto_types::TaskId, Vec<u8>>;
mod abi;
mod comdat;
mod inputs;
use bald_llvm_lto_policy::{last::Last, native, resolution};
mod orchestration;
use anyhow::Result;
use bald_dynamic_library::exports::{RuntimeString, callback_parts};
use bald_dynamic_library::library::DynamicLibrary;
use bald_llvm_lto_output as outputs;
use bald_llvm_lto_types::Module;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{c_char, c_void},
    io::Write,
    path::{Path, PathBuf},
};

/// The helper's request ABI (`BALD_LTO_ABI_VERSION` in adapter/abi.h).
const ABI_VERSION: u32 = 10;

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
    /// Compiled without optimization, which is quick.
    quick: bool,
    /// The selection depends on the optimized code of this module.
    inexact: std::cell::Cell<bool>,
}
impl Probe<'_> {
    /// Actual IR COMDAT identities, excluding sections invented by codegen.
    pub fn comdats(&self) -> impl Iterator<Item = &[u8]> {
        self.groups.iter().map(|group| group.name.as_ref())
    }
    /// Whether the sizes and contents of the probe's code may differ from
    /// those of the optimized code. Its names, selection kinds, directives
    /// and the sizes of its data do not.
    pub fn is_quick(&self) -> bool {
        self.quick
    }
    /// Ask for this quick probe's optimized code. The selector is then called
    /// again with it, whatever it returns now.
    pub fn needs_optimized(&self) {
        self.inexact.set(true);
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
    fingerprints: bald_llvm_lto_core::cache::Fingerprints,
    warnings: std::cell::RefCell<Vec<String>>,
    helper: Helper,
}
/// The helper's entry points, which threads may share. They are reached only
/// through the [`Compiler`] that keeps the library loaded.
struct Helper {
    create: abi::Create,
    destroy: abi::Destroy,
    inspect: abi::Inspect,
    discard: abi::Discard,
    run: abi::Run,
    skip_index: abi::SkipIndex,
}
impl Compiler {
    pub fn open(path: &Path, runtime: &bald_llvm_lto_core::runtime::Runtime) -> Result<Self> {
        let _operation = bald_llvm_lto_core::runtime::operation();
        let version = runtime.version();
        let library = DynamicLibrary::open(path)?;
        let actual = RuntimeString::HelperVersion.read(&library)?.to_str()?;
        if version != format!("LLVM version {actual}") {
            return Err(bald_llvm_lto_core::runtime::HelperMismatch(format!(
                "LLVM helper {actual} does not match libLTO ({version})"
            ))
            .into());
        }
        // A helper of another request ABI would misread what is asked of it.
        type AbiVersion = unsafe extern "C" fn() -> u32;
        let abi = bald_dynamic_library::optional_symbol!(library, c"bald_lto_abi_version", AbiVersion);
        // SAFETY: bald_lto_abi_version takes nothing and returns a u32.
        let abi = abi.map(|abi| unsafe { abi() });
        if abi != Some(ABI_VERSION) {
            let found = abi.map_or_else(|| "no request ABI".to_owned(), |abi| format!("request ABI {abi}"));
            return Err(bald_llvm_lto_core::runtime::HelperMismatch(format!(
                "LLVM helper {} speaks {found}, not {ABI_VERSION}; rebuild it with this Bald",
                path.display()
            ))
            .into());
        }
        runtime.connect_helper(&library)?;
        bald_llvm_lto_core::runtime::keep_loaded(path)?;
        Ok(Self {
            runtime_image: runtime.image().to_owned(),
            fingerprints: Default::default(),
            warnings: Default::default(),
            helper: Helper {
                create: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_create", abi::Create),
                destroy: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_destroy", abi::Destroy),
                inspect: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_inspect", abi::Inspect),
                discard: bald_dynamic_library::symbol!(&library, "bald_lto_inputs_discard", abi::Discard),
                skip_index: bald_dynamic_library::symbol!(&library, "bald_lto_skip_index", abi::SkipIndex),
                run: bald_dynamic_library::symbol!(&library, "bald_lto_run_configured", abi::Run),
            },
            _library: library,
            path: path.to_owned(),
        })
    }
    /// The helper's and LLVM's. Only caching asks for them.
    pub fn cache_fingerprints(&self) -> Result<[[u8; 32]; 2]> {
        self.fingerprints.get([&self.path, &self.runtime_image])
    }
    pub fn path(&self) -> &Path {
        &self.path
    }
    /// LLVM's warnings from the compilations so far, for the link to report
    /// under its own warning options.
    pub fn take_warnings(&self) -> Vec<String> {
        self.warnings.take()
    }
    /// LLVM must already be configured through the same Session/libLTO runtime.
    pub fn run(&self, request: EncodedRequest<'_>) -> Result<Vec<Vec<u8>>> {
        Ok(self.run_after(request, None, &mut Last::default())?.unwrap_or_default().into_values().collect())
    }
    /// `None` if LLVM would make what it made for `last`, of the same `Session`.
    /// Otherwise `last` becomes this compilation.
    pub fn run_after<'a>(
        &self,
        request: EncodedRequest<'_>,
        select: Option<&'a mut Select<'a>>,
        last: &mut Last,
    ) -> Result<Option<Tasks>> {
        let _operation = bald_llvm_lto_core::runtime::operation();
        let decoded = bald_lto_request::decode::decode(&request.payload)?;
        let mut warnings = Vec::new();
        let batch = orchestration::Batch::new(&decoded, request.modules)?;
        let tasks = batch.compile(&self.helper, select, &mut warnings, last);
        self.warnings.borrow_mut().append(&mut warnings);
        tasks
    }
}
#[derive(Default)]
struct Output {
    messages: outputs::messages::Messages,
    objects: Vec<Vec<u8>>,
    tasks: Tasks,
    files: Vec<native::File<'static>>,
    indexed: BTreeSet<Vec<u8>>,
    linked: Option<std::fs::File>,
    /// Emitted tasks' original module names.
    names: BTreeMap<bald_llvm_lto_types::TaskId, Vec<u8>>,
}
unsafe extern "C" fn emit(context: *mut c_void, kind: u32, data: *const c_char, len: usize) {
    // SAFETY: C++ serializes callbacks, joins its workers before returning,
    // and supplies a unique Output and readable bytes for each call.
    let (output, bytes) = unsafe { callback_parts::<Output>(context, data, len) };
    match kind {
        0 => output.objects.push(bytes.to_vec()),
        1 => output.messages.failure.extend_from_slice(bytes),
        2 => output.indexed.extend([bytes.to_vec()]),
        3..=6 => output.messages.add(kind, bytes),
        7 => {
            let result = output
                .linked
                .as_mut()
                .ok_or_else(|| std::io::Error::other("missing linked-object file"))
                .and_then(|file| file.write_all(bytes));
            if let Err(error) = result {
                output.messages.failure.extend_from_slice(error.to_string().as_bytes());
            }
        }
        8 => match outputs::messages::task_name(bytes) {
            Some(name) => output.names.extend([name]),
            None => output.messages.failure.extend_from_slice(b"invalid emitted task name"),
        },
        _ => output.messages.failure.extend_from_slice(b"invalid LLVM callback kind"),
    }
}
unsafe extern "C" fn emit_object(context: *mut c_void, task: u32, data: *const c_char, len: usize) {
    // SAFETY: LLVM serializes all callbacks using the same mutex, retains the
    // bytes through this call, and joins workers before returning to Rust.
    let (output, bytes) = unsafe { callback_parts::<Output>(context, data, len) };
    if bytes.is_empty() {
        return;
    }
    // Tasks may complete out of order; cached and freshly compiled objects use
    // the same task IDs. Preserve LLVM's task order when returning the result.
    output.tasks.insert(bald_llvm_lto_types::TaskId(task), bytes.to_vec());
}
impl Output {
    fn context(&mut self) -> *mut c_void {
        (self as *mut Self).cast()
    }
    fn check(&mut self, status: u32) -> Result<()> {
        self.messages.check(status)
    }
}

#[cfg(test)]
mod collection_tests;

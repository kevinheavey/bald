//! Rust drives COMDAT probes, selection, rewriting, and final compilation.
use super::{Compiler, Probe, Select, native, resolution};
use anyhow::{Context, Result, ensure};
use bald_llvm_lto_types::Module;
use bald_lto_request::{
    self as request_data,
    decode::{DecodedModule, Request, Symbols},
};
use std::collections::BTreeSet;

/// One positional pairing at the protocol boundary. Identifiers may be
/// rewritten for ThinLTO, so pairing uses order, never path equality.
pub(super) struct Batch<'a> {
    request: &'a Request<'a>,
    modules: &'a [Module<'a>],
}
impl<'a> Batch<'a> {
    pub(super) fn new(request: &'a Request<'a>, modules: &'a [Module<'a>]) -> Result<Self> {
        ensure!(request.modules.len() == modules.len(), "LTO input count does not match module count");
        Ok(Self { request, modules })
    }
    fn inputs(&self, compiler: &'a Compiler) -> Result<Compilation<'a>> {
        let request = self.request;
        let inputs =
            compiler.inputs(request.modules.iter().zip(self.modules).map(|(m, data)| (m.identifier, data.bytes)))?;
        ensure!(inputs.files.len() == self.modules.len(), "LTO resolution module count mismatch");
        Ok(Compilation { inputs, request })
    }
    fn probe(&self, index: usize) -> (Request<'a>, &'a [Module<'a>]) {
        (probe_request(self.request, index), std::slice::from_ref(&self.modules[index]))
    }
    pub(super) fn compile<'s>(
        self,
        compiler: &'a Compiler,
        mut select: Option<&'s mut Select<'s>>,
    ) -> Result<super::Tasks> {
        let mut compilation = self.inputs(compiler)?;
        let request = self.request;
        if !request.discarded_comdats.is_empty() {
            compilation.discard(&request.discarded_comdats)?;
        }
        let resolutions = if request.settings.flags() & request_data::NATIVE == 0 {
            compilation.ordered()?
        } else {
            let inputs = &mut compilation.inputs;
            let mut groups = BTreeSet::new();
            let mut rejected = Vec::new();
            native::plan(
                native::Mode::SelectComdats,
                &inputs.files,
                request.lists.symbols(),
                false,
                |kind, module, bytes| {
                    if kind == 0 {
                        groups.insert(bytes.to_vec());
                    } else {
                        rejected.push((module, bytes.to_vec()));
                    }
                },
            )?;
            if !groups.is_empty() {
                let selector =
                    select.as_mut().context("native COMDAT selection requires the object-format selector")?;
                let weak: BTreeSet<_> = groups.iter().filter_map(|name| name.strip_prefix(b"\0")).collect();
                let mut objects = Vec::new();
                for (i, file) in inputs.files.iter().enumerate() {
                    if !file.groups.iter().any(|group| groups.contains(group.name.as_ref()))
                        && !file.symbols.iter().any(|symbol| weak.contains(symbol.name.as_ref()))
                    {
                        continue;
                    }
                    let (part, single) = self.probe(i);
                    let probe = Batch::new(&part, single)?.inputs(compiler)?;
                    let plan = probe.native_resolutions::<true>(&[])?;
                    for bytes in probe.finish(&plan)?.into_values() {
                        objects.push((i, bytes));
                    }
                }
                let probes: Vec<_> = objects
                    .iter()
                    .map(|(module, bytes)| Probe {
                        module: *module,
                        bytes,
                        groups: &inputs.files[*module].groups,
                        choices: Default::default(),
                    })
                    .collect();
                let chosen = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| selector(&probes)))
                    .map_err(|_| anyhow::anyhow!("COMDAT selector panicked"))??;
                // Selectors return only keys from the supplied probes. Check the module
                // coordinate before handing decisions back to LLVM.
                ensure!(chosen.iter().all(|(i, _)| *i < self.modules.len()), "invalid COMDAT selection module");
                let choices: Vec<_> = probes
                    .iter()
                    .flat_map(|probe| {
                        probe.choices.take().into_iter().map(|(name, visible)| (probe.module, name, visible))
                    })
                    .collect();
                drop(probes);
                // The format selector uses extraction order, which can differ
                // from module order. Its kept facts supersede only speculative
                // ANY-group rejections; explicit rejected choices are added next.
                let selected: BTreeSet<_> =
                    choices.iter().map(|(module, name, _)| (*module, name.as_slice())).collect();
                rejected.retain(|(module, name)| !selected.contains(&(*module, name.as_slice())));
                let kept: Vec<_> = choices
                    .into_iter()
                    .filter_map(|(module, name, visible)| visible.then_some((module, name)))
                    .collect();
                inputs.preserve(&kept)?;
                rejected.extend(chosen);
            }
            let used = native::used_in(&compilation.inputs.files, &rejected);
            if !rejected.is_empty() {
                compilation.discard(&rejected)?;
            }
            // Rewriting may change both symbol order and membership. Resolve against
            // fresh LLVM metadata, never against the pre-selection snapshot.
            compilation.native_resolutions::<false>(&used)?
        };
        let mut resolutions = resolutions;
        if request.settings.flags() & request_data::LINKER_REDEFINED != 0 {
            let redefined: BTreeSet<_> = request.lists.interposable.iter().copied().collect();
            for (file, bits) in compilation.inputs.files.iter().zip(&mut resolutions) {
                for (symbol, bits) in file.symbols.iter().zip(bits) {
                    if redefined.contains(symbol.name.as_ref()) {
                        *bits = if symbol.flags & 16 != 0 { *bits | 8 } else { (*bits & !4) | 8 };
                    }
                }
            }
        }
        compilation.finish(&resolutions)
    }
}

/// Every resolution pass sees the latest metadata of the same LLVM handle.
struct Compilation<'a> {
    inputs: super::inputs::Inputs<'a>,
    request: &'a Request<'a>,
}
impl Compilation<'_> {
    fn discard(&mut self, rejected: &[(usize, Vec<u8>)]) -> Result<()> {
        self.inputs.discard(rejected)?;
        ensure!(self.inputs.files.len() == self.request.modules.len(), "LTO resolution module count mismatch");
        Ok(())
    }
    fn ordered(&self) -> Result<Vec<Vec<u8>>> {
        resolution::ordered(&self.request.modules, &self.inputs.files)
    }
    fn finish(self, resolutions: &[Vec<u8>]) -> Result<super::Tasks> {
        self.inputs.compile(self.request, resolutions)
    }
    /// `used` names stay visible beside the request's.
    fn native_resolutions<const PROBE: bool>(&self, used: &[Vec<u8>]) -> Result<Vec<Vec<u8>>> {
        let request = self.request;
        let mut symbols = request.lists.symbols();
        let visible: Vec<_>;
        if !used.is_empty() {
            visible = symbols.visible.iter().copied().chain(used.iter().map(Vec::as_slice)).collect();
            symbols.visible = &visible;
        }
        let files = &self.inputs.files;
        let mut result = vec![vec![]; files.len()];
        native::plan(
            if PROBE {
                native::Mode::Probe
            } else if request.settings.flags() & request_data::NATIVE_PREVAILING != 0 {
                native::Mode::NativePrevailing
            } else {
                native::Mode::Coff
            },
            files,
            symbols,
            request.settings.flags() & request_data::FORCE_MULTIPLE != 0,
            |kind, module, bytes| {
                if kind == 3 {
                    eprintln!("bald: warning: duplicate LLVM symbol: {}", String::from_utf8_lossy(bytes));
                } else {
                    result[module] = bytes.to_vec();
                }
            },
        )?;
        Ok(result)
    }
}
/// A probe is neither a published compilation nor a distributed ThinLTO job,
/// and is an object to select COMDATs from whatever the link emits.
fn probe_request<'a>(request: &'a Request<'a>, module: usize) -> Request<'a> {
    let settings = request.settings.for_probe(
        request_data::PROCESS_LIFETIME
            | request_data::REGULAR_OBJECT
            | request_data::INDEX_ONLY
            | request_data::EMIT_INDEXES
            | request_data::EMIT_IMPORTS
            | request_data::EMIT_LLVM
            | request_data::EMIT_ASM
            | request_data::SAVE_MACHO_OBJECTS
            | request_data::CS_PROFILE_GENERATE,
    );

    let mut strings = request.strings;
    strings.temps = &[];
    strings.linked_objects = &[];
    strings.dwo_dir = &[];
    strings.sample_profile = &[];
    strings.cs_profile = &[];
    strings.native_object = &[];
    Request {
        discarded_comdats: vec![],
        settings,
        strings,
        lists: request.lists.for_probe(),
        modules: vec![DecodedModule { identifier: request.modules[module].identifier, symbols: Symbols::Ordered(&[]) }],
    }
}

#[test]
fn same_shape_probes_keep_the_corresponding_bitcode_and_wire_name() {
    use bald_llvm_lto_types::Resolutions;
    let module = |identifier, bytes| Module { identifier, bytes, resolutions: Resolutions::Ordered(vec![1]) };
    let modules = [module("first.o", b"aaa"), module("second.o", b"bbb")];
    let config = request_data::Config { partitions: 1, ..Default::default() };
    let encoded = super::EncodedRequest::new(&config, &modules, |name| {
        Ok(bald_llvm_lto_types::replace_module_suffix(name, ".o", ".bc").unwrap().into())
    })
    .unwrap();
    let wire = request_data::encode(
        &config,
        &[
            request_data::Module { identifier: "first.bc".into(), symbols: &modules[0].resolutions },
            request_data::Module { identifier: "second.bc".into(), symbols: &modules[1].resolutions },
        ],
    )
    .unwrap();
    assert_eq!(encoded.payload, wire);
    assert!(std::ptr::eq(encoded.modules, &modules[..]));
    let request = request_data::decode::decode(&encoded.payload).unwrap();
    assert!(Batch::new(&request, &modules[..1]).is_err());
    let batch = Batch::new(&request, encoded.modules).unwrap();
    for (index, expected) in [(1, b"second.bc".as_slice()), (0, b"first.bc".as_slice())] {
        let (request, single) = batch.probe(index);
        assert_eq!(request.modules.len(), 1);
        assert_eq!(request.modules[0].identifier, expected);
        assert_eq!(single.len(), 1);
        assert!(std::ptr::eq(&single[0], &modules[index]));
    }
}

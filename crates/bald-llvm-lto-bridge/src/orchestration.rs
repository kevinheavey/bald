//! Rust drives COMDAT probes, selection, rewriting, and final compilation.
use super::{Helper, Probe, Select, native, resolution};
use anyhow::{Context, Result, ensure};
use bald_llvm_lto_policy::last::{Asked, Last};
use bald_llvm_lto_types::Module;
use bald_lto_request::{
    self as request_data,
    decode::{DecodedModule, Request, Symbols},
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

/// What compiling `module` alone gave, and what LLVM said.
struct Probed {
    module: usize,
    quick: bool,
    log: Vec<u8>,
    warnings: Vec<String>,
    objects: Result<super::Tasks>,
}
/// A selector's decisions, by module: the groups and weak names to drop, and
/// the kept groups, with whether to preserve them.
type Selected = (Vec<(usize, Vec<u8>)>, Vec<(usize, Vec<u8>, bool)>);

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
    fn inputs(&self, helper: &'a Helper) -> Result<Compilation<'a>> {
        let request = self.request;
        let inputs =
            helper.inputs(request.modules.iter().zip(self.modules).map(|(m, data)| (m.identifier, data.bytes)))?;
        ensure!(inputs.files.len() == self.modules.len(), "LTO resolution module count mismatch");
        Ok(Compilation { inputs, request })
    }
    fn probe(&self, index: usize) -> (Request<'a>, &'a [Module<'a>]) {
        (probe_request(self.request, index), std::slice::from_ref(&self.modules[index]))
    }
    /// One module compiled alone. A `quick` one is not optimized, and LLVM's
    /// messages about it are left to the final compilation.
    fn probe_alone(&self, helper: &Helper, index: usize, quick: bool) -> Probed {
        let (mut log, mut warnings) = (Vec::new(), Vec::new());
        let (mut part, single) = self.probe(index);
        if quick {
            part.settings = part.settings.unoptimized();
        }
        let objects = Batch::new(&part, single).and_then(|batch| batch.inputs(helper)).and_then(|probe| {
            let plan = probe.native_resolutions::<true>(&[], &mut log)?;
            let mut messages = Vec::new();
            let objects = probe.finish(&plan, &mut warnings, Some(&mut messages)).map(|(objects, _)| objects);
            if !quick {
                log.extend(messages);
            }
            objects
        });
        if quick {
            if objects.is_err() {
                // Only the optimized code decides whether a module compiles.
                return self.probe_alone(helper, index, false);
            }
            warnings.clear();
        }
        Probed { module: index, quick, log, warnings, objects }
    }
    /// Compile each of `modules` alone, on as many threads as code generation
    /// may use. After an error, later modules may be missing.
    fn probes(&self, helper: &Helper, modules: &[usize], quick: bool) -> Vec<Probed> {
        let mut done = bald_llvm_lto_core::parallel::until_failure(
            modules,
            self.request.settings.words()[3] as usize,
            |&module| self.probe_alone(helper, module, quick),
            |probed| probed.objects.is_err(),
        );
        done.sort_by_key(|probed| probed.module);
        done
    }
    /// Let `selector` choose among the COMDATs of `modules`, compiled alone.
    /// They are compiled again, optimized, only if it asks for that. Messages
    /// and the first error are those of one module after another.
    fn select(
        &self,
        helper: &Helper,
        modules: &[usize],
        files: &[native::File<'static>],
        selector: &mut Select<'_>,
        warnings: &mut Vec<String>,
    ) -> Result<Selected> {
        let mut probed = self.probes(helper, modules, true);
        let selected = loop {
            if probed.iter().any(|probed| probed.objects.is_err()) {
                break None;
            }
            let probes: Vec<_> = (probed.iter())
                .flat_map(|probed| probed.objects.iter().flat_map(BTreeMap::values).map(move |bytes| (probed, bytes)))
                .map(|(probed, bytes)| Probe {
                    module: probed.module,
                    bytes,
                    groups: &files[probed.module].groups,
                    choices: Default::default(),
                    quick: probed.quick,
                    inexact: Default::default(),
                })
                .collect();
            let chosen = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| selector(&probes)))
                .map_err(|_| anyhow::anyhow!("COMDAT selector panicked"))
                .flatten();
            let inexact: BTreeSet<_> =
                probes.iter().filter(|probe| probe.quick && probe.inexact.get()).map(|probe| probe.module).collect();
            if inexact.is_empty() {
                let choices = probes.iter().flat_map(|probe| {
                    probe.choices.take().into_iter().map(|(name, visible)| (probe.module, name, visible))
                });
                break Some(chosen.map(|rejected| (rejected, choices.collect())));
            }
            drop(probes);
            probed.retain(|probed| !inexact.contains(&probed.module));
            probed.extend(self.probes(helper, &inexact.into_iter().collect::<Vec<_>>(), false));
            probed.sort_by_key(|probed| probed.module);
        };
        for Probed { log, warnings: mut said, objects, .. } in probed {
            let _ = std::io::stderr().write_all(&log);
            warnings.append(&mut said);
            objects?;
        }
        selected.context("no COMDAT selection")?
    }
    pub(super) fn compile<'s>(
        self,
        helper: &'a Helper,
        mut select: Option<&'s mut Select<'s>>,
        warnings: &mut Vec<String>,
        last: &mut Last,
    ) -> Result<Option<super::Tasks>> {
        let mut compilation = self.inputs(helper)?;
        let request = self.request;
        if !request.discarded_comdats.is_empty() {
            compilation.discard(&request.discarded_comdats)?;
        }
        let mut comdats = (Vec::new(), Vec::new());
        let mut resolutions = if request.settings.flags() & request_data::NATIVE == 0 {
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
                let affected = inputs.files.iter().enumerate().filter(|(_, file)| {
                    file.groups.iter().any(|group| groups.contains(group.name.as_ref()))
                        || file.symbols.iter().any(|symbol| weak.contains(symbol.name.as_ref()))
                });
                let affected: Vec<_> = affected.map(|(module, _)| module).collect();
                let (chosen, choices) = self.select(helper, &affected, &inputs.files, selector, warnings)?;
                // Selectors return only keys from the supplied probes. Check the module
                // coordinate before handing decisions back to LLVM.
                ensure!(chosen.iter().all(|(i, _)| *i < self.modules.len()), "invalid COMDAT selection module");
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
                comdats.0 = kept;
                rejected.extend(chosen);
            }
            let used = native::used_in(&compilation.inputs.files, &rejected);
            if !rejected.is_empty() {
                compilation.discard(&rejected)?;
            }
            // Rewriting may change both symbol order and membership. Resolve against
            // fresh LLVM metadata, never against the pre-selection snapshot.
            comdats.1 = rejected;
            compilation.native_resolutions::<false>(&used, &mut std::io::stderr())?
        };
        if request.settings.flags() & request_data::LINKER_REDEFINED != 0 {
            native::redefine(&compilation.inputs.files, &request.lists.interposable, &mut resolutions);
        }
        let asked = Asked::new(request, self.modules.iter().map(|module| module.bytes), comdats, resolutions);
        if let Some(said) = last.again(&asked, &compilation.inputs.files) {
            warnings.extend_from_slice(said);
            return Ok(None);
        }
        let earlier = warnings.len();
        let (tasks, printed) = compilation.finish(&asked.resolutions, warnings, None)?;
        last.set(asked, warnings[earlier..].to_vec(), printed);
        Ok(Some(tasks))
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
    fn finish(
        self,
        resolutions: &[Vec<u8>],
        warnings: &mut Vec<String>,
        log: Option<&mut Vec<u8>>,
    ) -> Result<(super::Tasks, bool)> {
        self.inputs.compile(self.request, resolutions, warnings, log)
    }
    /// `used` names stay visible beside the request's. Warnings go to `log`.
    fn native_resolutions<const PROBE: bool>(&self, used: &[Vec<u8>], log: &mut dyn Write) -> Result<Vec<Vec<u8>>> {
        let request = self.request;
        // No list changes a probe's resolutions.
        let mut symbols = if PROBE { Default::default() } else { request.lists.symbols() };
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
                    let name = String::from_utf8_lossy(bytes);
                    let _ = writeln!(log, "bald: warning: duplicate LLVM symbol: {name}");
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
        lists: Default::default(),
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

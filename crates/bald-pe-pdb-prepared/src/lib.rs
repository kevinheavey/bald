#![forbid(unsafe_code)]

//! What a PDB needs of its objects that can be done before the image is
//! laid out, or as its modules are collected.

use anyhow::{Result, ensure};
use bald_pdb_index::index;
use bald_pdb_model::{Module, ModuleStream, TypeSource};
use bald_pdb_msf_file::{place::Placer, prefix::Batch};
use bald_pdb_symbols::draft_module_stream;
use bald_pdb_type_merge::types;

/// Type merging depends on input types and names, not output section addresses.
/// Retain the borrowed inputs so a later writer cannot accidentally apply these
/// maps to different modules or different CodeView storage.
pub struct PreparedTypes<'a> {
    sources: Vec<TypeSource<'a>>,
    type_server_dir: Option<std::path::PathBuf>,
    type_server_inputs: Vec<([u8; 16], std::path::PathBuf)>,
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    merged: bald_codeview_types::Merged,
    /// The blocks of the streams that `draft` built, if it placed those.
    placed: Option<Batch>,
}

/// Below this many bytes expected, a PDB's copy is too short to share.
const PLACED_MIN: usize = 128 << 20;

impl PreparedTypes<'_> {
    /// What the merged type and ID records take in the PDB: a lower bound
    /// on its size, as every stream's bytes take pages of their own.
    pub fn stream_bytes(&self) -> usize {
        self.merged.types.bytes.len() + self.merged.ids.bytes.len()
    }

    /// Build all but the names of `module`'s stream, module `index` in the
    /// PDB, where no module imports types from another.
    /// With `placer`, the stream goes there, for `place` to hand over what
    /// is left of it in memory.
    pub fn draft(&self, par: &bald_par::Par, index: usize, module: &mut Module<'_>, placer: Option<&Placer<'_>>) {
        // Those lose their debug information.
        if !self.merged.unusable.iter().any(|&(unusable, _)| unusable == index) {
            let types = bald_pdb_symbols::ModuleTypes::new(&self.merged, index, &[]);
            let draft = draft_module_stream(par, module, types, &self.merged.ids).and_then(|mut draft| {
                let ModuleStream { bytes, symbols_size, globals, scan, .. } = &mut draft.stream;
                *scan = Some(index::scan(bytes, *symbols_size, globals)?);
                Ok(draft)
            });
            module.draft = Some(draft);
            module.release_draft_inputs();
        }
        if let Some(placer) = placer {
            let bytes = match &mut module.draft {
                Some(Ok(draft)) => std::mem::take(&mut draft.stream.bytes),
                _ => Vec::new(),
            };
            // The stream ends with an empty list of global references.
            placer.submit(index, bytes, 4);
        }
    }

    /// Where `draft` puts the streams of `modules` modules, whose objects have
    /// `input_bytes`, in a PDB whose file may start in `out`; `None` where
    /// the PDB is small.
    pub fn placer<'o>(
        &self,
        modules: usize,
        input_bytes: usize,
        options: (Option<u32>, bool),
        out: Option<&'o mut [u8]>,
    ) -> Result<Option<Placer<'o>>> {
        let expected = self.expected_bytes(input_bytes);
        if expected < PLACED_MIN {
            return Ok(None);
        }
        let (page_size, guid_of_contents) = options;
        // Of another size only if the PDB outgrows this one's limits.
        let block_size = match page_size {
            Some(size) => size as usize,
            None => bald_pdb_msf_write::write::choose_block_size(&vec![1 << 30; expected.div_ceil(1 << 30)])?,
        };
        Ok(Some(Placer::new(modules, block_size, guid_of_contents, out)))
    }

    /// The merged types, and the blocks of the modules' streams, for a PDB
    /// of `modules`, which must be what they were prepared from.
    pub fn for_inputs(
        self,
        modules: &[Module<'_>],
        type_server_dir: Option<&std::path::Path>,
        type_server_inputs: &[([u8; 16], std::path::PathBuf)],
        ifcs: Option<&bald_pdb_type_server::ifc::Inputs>,
    ) -> Result<(bald_codeview_types::Merged, Option<Batch>)> {
        ensure!(
            self.type_server_dir.as_deref() == type_server_dir
                && self.type_server_inputs == type_server_inputs
                && self.ifcs.map(std::ptr::from_ref) == ifcs.map(std::ptr::from_ref)
                && self.sources.len() == modules.len()
                && self.sources.iter().zip(modules.iter()).all(|(source, module)| {
                    source.name == module.name
                        && source.types.len() == module.types.len()
                        && std::ptr::eq(source.types.as_ptr(), module.types.as_ptr())
                }),
            "prepared PDB types do not match the module inputs"
        );
        Ok((self.merged, self.placed))
    }

    /// How much of the PDB's file to prepare ahead of its modules, whose
    /// objects have `input_bytes`: all of it, about, where too much does no
    /// harm (`bald_output_early_map`), and otherwise what there is so far.
    pub fn bytes_ahead(&self, input_bytes: usize) -> usize {
        if cfg!(windows) { self.stream_bytes() } else { self.expected_bytes(input_bytes) }
    }

    /// About how large the PDB is, from what is known before it is built.
    pub fn expected_bytes(&self, input_bytes: usize) -> usize {
        // Clang's, Godot's and Chromium's are a fifth to a third of their
        // objects.
        self.stream_bytes() + input_bytes / 5
    }

    /// Take over the streams of `modules`, all of which `draft` gave a placer
    /// that ended with these.
    pub fn place(&mut self, (batch, streams): (Batch, Vec<Vec<u8>>), modules: &mut [Module<'_>]) -> Result<()> {
        ensure!(streams.len() == modules.len(), "PDB module streams do not match the modules");
        for (index, (module, stream)) in modules.iter_mut().zip(streams).enumerate() {
            if let Some(Ok(draft)) = &mut module.draft {
                draft.stream.bytes = stream;
                draft.head = if batch.is_copied() { batch.head(index) } else { 0 };
            }
        }
        self.placed = Some(batch);
        Ok(())
    }
}

pub fn prepare_types_with_servers<'a>(
    par: &bald_par::Par,
    sources: &[TypeSource<'a>],
    type_server_dir: Option<&std::path::Path>,
    inputs: &[([u8; 16], std::path::PathBuf)],
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    ready: &bald_pdb_type_facts::ahead::Ready,
) -> Result<PreparedTypes<'a>> {
    Ok(PreparedTypes {
        merged: types::merge_sources_with_ifc_timed(par, sources, type_server_dir, inputs, ifcs, ready, &mut |_| {})?,
        ifcs,
        type_server_inputs: inputs.to_vec(),
        sources: sources.to_vec(),
        type_server_dir: type_server_dir.map(std::path::Path::to_owned),
        placed: None,
    })
}

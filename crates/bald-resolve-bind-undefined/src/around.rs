//! The sections, script and libraries of a real link.
use crate::{Inputs, bind::Surroundings};
use bald_dso_definitions::DsoSym;
use bald_dso_first_definition::FirstDefinitions;
use bald_input_types::DsoId;
use bald_resolve_section_names as section_names;
use bald_resolve_types::{Definition, DynamicSource, Global, StrongReference, start_stop_spells};
use rustc_hash::FxHashSet;

pub(crate) struct Around<'a, 'link> {
    par: &'a bald_par::Par,
    inputs: Inputs<'a, 'link>,
    /// The sections that some undefined name may ask for.
    marker_names: &'a [&'link [u8]],
    /// Those of them in the output, searched at the first question.
    sections: Option<FxHashSet<&'link [u8]>>,
    output_names: Option<Vec<&'link [u8]>>,
    /// The first library (on the line, in order) defining each name,
    /// looked up for every candidate in parallel before the ordered pass.
    providers: Vec<Option<(usize, &'a DsoSym<'link>)>>,
    regular_strong: Option<FxHashSet<&'link [u8]>>,
    /// The names the script assigns, collected at the first question.
    script_names: Option<FxHashSet<&'a [u8]>>,
}

impl<'a, 'link> Around<'a, 'link> {
    pub(crate) fn new(
        par: &'a bald_par::Par,
        inputs: Inputs<'a, 'link>,
        names: &[&'link [u8]],
        marker_names: &'a [&'link [u8]],
    ) -> Self {
        let first = FirstDefinitions::new(par, inputs.dsos.iter().collect(), names.len());
        let provider = |name: &&'link [u8]| first.get(name);
        // Without an index a probe walks the libraries in order: Blender's 3k
        // names in 41 libraries repay a parallel pass, a small link's few dozen
        // in a handful do not.
        let providers = if inputs.dsos.is_empty() {
            Vec::new()
        } else if names.len().saturating_mul(inputs.dsos.len()) >= 32 << 10 {
            use rayon::prelude::*;
            par.iter(names).with_min_len(256).map(provider).collect()
        } else {
            names.iter().map(provider).collect()
        };
        Self {
            par,
            inputs,
            marker_names,
            sections: None,
            output_names: None,
            providers,
            regular_strong: None,
            script_names: None,
        }
    }

    fn output_names(&mut self) -> &[&'link [u8]] {
        let Self { par, inputs, output_names, .. } = self;
        output_names.get_or_insert_with(|| section_names::alloc_output_names(par, inputs.files))
    }

    /// Some object refers to the name with a strong symbol of its own.
    fn has_strong_reference(&mut self, name: &[u8]) -> bool {
        let files = self.inputs.files;
        self.regular_strong
            .get_or_insert_with(|| {
                files
                    .iter()
                    .flat_map(|file| {
                        file.symbols[file.first_global..]
                            .iter()
                            .filter(|symbol| symbol.is_undef() && symbol.binding() != bald_elf_types::STB_WEAK)
                            .map(|symbol| file.sym_name(symbol))
                    })
                    .collect()
            })
            .contains(name)
    }
    /// Whether the import stays weak: no object needs the name.
    ///
    /// LLD glob roots mark shared symbols used without strengthening
    /// a weak provider's binding. Explicit -u and a real strong
    /// declaration still strengthen it, even when forcing replaced its
    /// reference origin. Build this cold set only when needed.
    #[inline]
    fn binds_weakly(&mut self, global: &Global<'link>, definition: &DsoSym<'link>) -> bool {
        let Some(reference) = global.strong_ref() else { return true };
        if !self.inputs.symbols.ld_lld || reference != StrongReference::Forced || !definition.weak {
            return false;
        }
        if (self.inputs.explicit_undefined)(global.name()) {
            return false;
        }
        !self.has_strong_reference(global.name())
    }
}

impl<'link> Surroundings<'link> for Around<'_, 'link> {
    fn has_section(&mut self, name: &'link [u8]) -> bool {
        let Self { par, inputs, marker_names, sections, .. } = self;
        if inputs.symbols.ld_lld && section_names::script_present(inputs.script_layout, name) {
            return true;
        }
        sections
            .get_or_insert_with(|| section_names::present_in(par, inputs.files, marker_names, inputs.script_layout))
            .contains(name)
    }

    fn has_input_section(&mut self, name: &'link [u8]) -> bool {
        section_names::present(self.par, self.inputs.files, &[name]).contains(name)
    }

    fn has_output_section(&mut self, name: &'link [u8]) -> bool {
        section_names::script_present(self.inputs.script_layout, name)
            || self.output_names().binary_search(&name).is_ok()
    }

    fn renamed(&mut self, name: &'link [u8]) -> bool {
        if self.inputs.symbols.ld_lld && name == b".ARM.exidx" {
            return self.inputs.script_layout.is_some_and(bald_elf_reserved_symbols::exidx_removed);
        }
        section_names::renamed(self.inputs.files, self.inputs.script_layout, name)
    }

    fn spelled(&mut self, suffix: &'link [u8]) -> Option<&'link [u8]> {
        self.output_names().iter().copied().find(|section| start_stop_spells(section, suffix))
    }

    fn assigned(&mut self, name: &'link [u8]) -> bool {
        let symbols = self.inputs.script_symbols;
        self.script_names.get_or_insert_with(|| symbols.iter().map(|&(name, ..)| name).collect()).contains(name)
    }

    fn library_needs(&mut self, name: &'link [u8]) -> bool {
        self.inputs.dsos.iter().any(|dso| dso.refs.iter().any(|reference| reference.name == name))
    }

    #[inline]
    fn provided(&mut self, at: usize, global: &Global<'link>) -> Option<Definition> {
        let (index, definition) = (*self.providers.get(at)?)?;
        let weak = self.binds_weakly(global, definition);
        Some(Definition::Dynamic {
            source: DynamicSource::provider(DsoId::from_usize_unchecked(index)),
            sym_type: definition.import_type(),
            size: definition.size,
            weak,
        })
    }
}

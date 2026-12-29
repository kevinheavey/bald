//! Early checks for edits to initializer arrays and the thread-local template.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::Tables;
use bald_elf_replace_moves::Closure;
use bald_elf_replace_refused::Movement;
use bald_elf_types::{SHF_TLS, SHN_UNDEF, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY, STB_LOCAL, STT_TLS};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;

fn edited<'a, 'link>(changed: &'a [Changed<'link>]) -> impl Iterator<Item = &'a Changed<'link>> {
    changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none())
}
pub(crate) fn check_arrays(par: &bald_par::Par, image: &Image<'_>, changed: &[Changed<'_>]) -> Result<(), String> {
    edited(changed).try_for_each(|c| arrays(par, image, c))
}
/// After the backoff check a retry can adopt owners and update liveness,
/// but the planner cannot replace the edits that passed the check.
///
/// ```compile_fail,E0599
/// use bald_elf_replace_complete::sooner::TemplateChecked;
/// fn discard_edits(checked: &mut TemplateChecked<'_>) {
///     checked.changes().clear();
/// }
/// ```
pub struct TemplateChecked<'a>(pub(super) Vec<Changed<'a>>);
impl<'a> TemplateChecked<'a> {
    #[inline]
    pub fn changes(&self) -> &[Changed<'a>] {
        &self.0
    }

    #[inline]
    pub fn apply(
        &mut self,
        par: &bald_par::Par,
        (image, required, elf): (&Image<'_>, &FxHashSet<Vec<u8>>, &bald_args_elf::ElfArgs),
        shelf: &'a Shelf<'_, '_, '_>,
        gc: &crate::gc::Collection<'a>,
        unused: &mut FxHashSet<Vec<u8>>,
        hidden: &bald_elf_replace_state::calls::Proof,
    ) -> Result<(), String> {
        self.0.iter().try_for_each(|c| hooks(c, required, &elf.layout.keep_unique))?;
        if elf.layout.warn_symbol_ordering {
            self.0.iter().try_for_each(|c| ordered(c, elf))?;
        }
        bald_elf_replace_imports::listed::kept(par, &self.0, elf, shelf)?;
        if let crate::gc::Collection::Direct(population) = gc {
            population.apply(par, image, shelf, &mut self.0, unused)?;
        }
        // Completion and movement can admit owners after the initial inputs.
        for input in &mut self.0 {
            input.old.gnu_calls.retain(|key| hidden.contains(key));
        }
        Ok(())
    }

    /// Tell whose copies of COMDAT groups the link keeps
    /// ([`bald_elf_replace_winners::settle`]): whether objects were added.
    #[inline]
    pub fn settle(
        &mut self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        collects: bool,
    ) -> Result<bool, String> {
        bald_elf_replace_winners::settle(par, image, shelf, &mut self.0, collects)
    }

    #[inline]
    pub fn adopt<'link: 'a>(
        &mut self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, 'link>,
        relaid: &mut bald_elf_replace_relay::Relaid,
    ) -> Result<(), String> {
        relaid.adopt(par, (shelf.loaded, image, shelf.state), &mut self.0, shelf)
    }

    #[inline]
    pub fn template_objects(
        &mut self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        tables: &OnceCell<Tables<'a>>,
    ) -> Result<FxHashMap<String, u64>, String> {
        bald_elf_replace_template::objects(par, shelf.loaded, image, shelf.state, &mut self.0, shelf, tables)
    }

    #[inline]
    pub fn include(
        &mut self,
        par: &bald_par::Par,
        closure: Closure,
        request: Movement,
        (ordinary, required): (bool, &FxHashSet<Vec<u8>>),
        image: &Image<'_>,
        inputs: (&'a Shelf<'_, '_, '_>, &OnceCell<Tables<'a>>),
    ) -> Result<Closure, String> {
        closure.include(par, request, ordinary, required, image, &mut self.0, inputs)
    }
}
/// Check the previous link's template backoff once, before planning can
/// record a new attempt and restart with the template's other users.
///
/// Another name the link gave a thread-local (`required` has its target)
/// would keep the old offset, and unchanged objects read through it.
pub fn template<'a>(
    changed: Vec<Changed<'a>>,
    shelf: &Shelf<'_, '_, '_>,
    (par, image, required): (&bald_par::Par, &Image<'_>, &FxHashSet<Vec<u8>>),
) -> Result<TemplateChecked<'a>, String> {
    let thread_local = |c: &Changed<'_>| {
        c.old.tls_shape.is_some() || c.object.elf.sections.iter().any(|section| section.flags & SHF_TLS != 0)
    };
    let names = || required.iter().map(Vec::as_slice).collect();
    if !required.is_empty()
        && edited(&changed).any(thread_local)
        && image.globals(par, &names()).values().any(|symbol| symbol.is_none_or(|symbol| symbol.kind() == STT_TLS))
    {
        return Err("a thread-local name the link itself refers to may move".into());
    }
    let new = |c: &Changed<'_>| c.old.tls_shape.is_none() && c.old.ranges.is_empty() && c.old.globals.is_empty();
    let reshaped = |c: &Changed<'_>| {
        let has = c.object.elf.sections.iter().any(|section| section.flags & SHF_TLS != 0);
        let shape = bald_elf_replace_tls::shape(&c.object);
        c.old.tls_shape.is_some_and(|had| had != shape) || new(c) && has
    };
    if edited(&changed).any(reshaped) {
        if bald_elf_replace_spaced::Record::of(shelf.context.cache_read().cache_path()).template_waits() {
            return Err("thread-local data changes each thread's block, which was not laid out again last time".into());
        }
        bald_elf_replace_template::few(shelf.loaded, shelf.state)?;
    }
    Ok(TemplateChecked(changed))
}

/// `-init` and `-fini` name symbols (`_init` and `_fini` by default) that
/// need not exist: the dynamic table has a tag only for one that does. An
/// object that starts or stops defining one of the names the link itself
/// refers to (`required`) would leave the table as it was. LLD warns of a
/// `--keep-unique` name (`unique`) that nothing defines.
fn hooks(c: &Changed<'_>, required: &FxHashSet<Vec<u8>>, unique: &[String]) -> Result<(), String> {
    let refers = |name: &[u8]| {
        matches!(name, b"_init" | b"_fini")
            || required.contains(name)
            || unique.iter().any(|unique| unique.as_bytes() == name)
    };
    let symbols = c.object.symbols.iter().enumerate();
    let defines: FxHashSet<&[u8]> = symbols
        .filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF))
        .map(|(i, _)| c.object.symbol_name(i))
        .filter(|name| refers(name))
        .collect();
    let defined = |name: &[u8]| c.old.globals.contains_key(name);
    let starts = defines.iter().copied().find(|name| !defined(name));
    let stops = || c.old.globals.keys().map(Vec::as_slice).find(|name| refers(name) && !defines.contains(name));
    match starts.or_else(stops) {
        Some(name) => Err(format!("{} is a name the link itself refers to", String::from_utf8_lossy(name))),
        None => Ok(()),
    }
}

/// The link warns of a name in `--symbol-ordering-file` or
/// `--call-graph-ordering-file` that no object defines: another one may
/// define what this object stops defining, or not.
fn ordered(c: &Changed<'_>, elf: &bald_args_elf::ElfArgs) -> Result<(), String> {
    let (order, calls) = (&elf.layout.symbol_order, &elf.optimization.call_graph_order);
    if order.is_empty() && calls.is_empty() {
        return Ok(());
    }
    let mut gone: FxHashSet<&[u8]> = c.old.globals.keys().chain(&c.old.locals).map(Vec::as_slice).collect();
    for (i, _) in c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.shndx != u32::from(SHN_UNDEF)) {
        gone.remove(c.object.symbol_name(i));
    }
    // Asked of the few names that go, as the file may list a whole program's.
    let called = calls.iter().flat_map(|edge| [edge.caller.as_bytes(), edge.callee.as_bytes()]);
    match (!gone.is_empty()).then(|| order.iter().chain(called).find(|name| gone.contains(name))).flatten() {
        Some(name) => Err(format!("a symbol ordering file names {}, which goes", String::from_utf8_lossy(name))),
        None => Ok(()),
    }
}

/// An array of initializers is in the link's order. A changed object's
/// entries go where its entries were; for one that had none, or has none
/// left, the array is laid out again (`bald_elf_replace_arrays`), where
/// nothing but the loader reads how long it is.
fn arrays(par: &bald_par::Par, image: &Image<'_>, c: &Changed<'_>) -> Result<(), String> {
    for kind in [SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY] {
        let Some(table) = image.elf.sections.iter().position(|section| section.kind == kind) else {
            continue;
        };
        let (section, name) = (image.elf.sections[table], image.elf.section_name(table).unwrap_or_default());
        let within = |&(at, size, _): &(u64, u64, bool)| {
            size != 0 && at < section.addr.saturating_add(section.size) && section.addr < at.saturating_add(size)
        };
        let had = c.old.replaced().iter().any(within);
        let of_kind = |i: &usize| c.object.elf.sections[*i].kind == kind && c.object.elf.sections[*i].size != 0;
        let mut has = (0..c.object.elf.sections.len()).filter(of_kind);
        // (One in a group may be another object's to keep: the plan tells.)
        let first = !had && has.clone().any(|i| c.object.group_of[i].is_none());
        let last = had && has.next().is_none();
        if let Some(which) = bald_elf_replace_arrays::SECTIONS.iter().position(|&section| section == kind) {
            if first || last {
                bald_elf_replace_arrays::resizable(par, image, which)?;
            }
            continue;
        }
        if first {
            return Err(format!("{} is ordered by its place in the image", String::from_utf8_lossy(name)));
        }
        if last {
            let name = String::from_utf8_lossy(name);
            return Err(format!("a removed contribution belongs to an ordered output section, {name}"));
        }
    }
    Ok(())
}

//! A re-placing patch's plan, kept for the attempt after it.
//!
//! A link that collects unused sections imports a name only for a section
//! it keeps, which the patch knows once it is planned. An attempt that
//! planned imports nothing kept uses, or dropped one still used, is made
//! again at once with them settled: the same objects, the same layout. The
//! plan reads the imports only to refuse a changed object's definition of
//! an imported name, which fewer imports never newly refuse, and numbers
//! them only for resolution, which follows. So the next attempt takes this
//! plan with the new imports' numbers instead of planning again (a third of
//! a patch that lays out 600 objects).
use bald_elf_replace_image::Import;
use bald_elf_replace_plan::{Areas, Plan};
use std::cell::RefCell;

/// A plan, and the layout's cursors after it, of the objects `keys` with
/// the new imports named `added`; neither resolved nor applied.
struct Planned {
    keys: Vec<String>,
    plan: Plan,
    areas: Areas,
    added: Vec<Vec<u8>>,
}

/// Where an attempt leaves its plan for the next. Its owner makes one for
/// the attempts that differ in their imports alone: of the same objects,
/// movable names and template.
#[derive(Default)]
pub struct Slot(RefCell<Option<Planned>>);

impl Slot {
    /// The plan the attempt before left for the objects `keys`, now with
    /// `imports` as the new imports, unless the image is a shared library's
    /// (whose new exports are numbered after the new imports); else the
    /// plan `make` makes.
    pub fn take_or<'k, E>(
        &self,
        keys: impl Iterator<Item = &'k str>,
        shared: bool,
        imports: &[(Vec<u8>, Import)],
        areas: &mut Areas,
        make: impl FnOnce(&mut Areas) -> Result<Plan, E>,
    ) -> Result<Plan, E> {
        match self.0.take().filter(|left| !shared && left.keys.iter().map(String::as_str).eq(keys)) {
            Some(mut left) => {
                for name in &left.added {
                    left.plan.imports.remove(name);
                }
                left.plan.imports.extend(imports.iter().cloned());
                *areas = left.areas;
                Ok(left.plan)
            }
            None => make(areas),
        }
    }

    /// Leave `plan`, of the objects `keys` with `imports`, for the attempt
    /// after this one, which settles the imports.
    pub fn leave<'k>(
        &self,
        keys: impl Iterator<Item = &'k str>,
        plan: Plan,
        areas: Areas,
        imports: &[(Vec<u8>, Import)],
    ) {
        let keys = keys.map(str::to_owned).collect();
        let added = imports.iter().map(|(name, _)| name.clone()).collect();
        *self.0.borrow_mut() = Some(Planned { keys, plan, areas, added });
    }
}

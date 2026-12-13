//! Local type indices are meaningful only against their own input object.
//! Keep the existing dense rows, but construct and borrow them with that input.

use crate::object::Object;
use bald_wasm_types::types::{FlatOrder, TypeGroups, Types};

/// The original object order and the rows produced while interning its active
/// type groups. No constructor accepts precomputed rows.
pub struct Numbered<'a> {
    objects: Vec<Object<'a>>,
    active: Vec<bool>,
    rows: Vec<Vec<u32>>,
}

impl<'a> Numbered<'a> {
    pub fn intern(objects: Vec<Object<'a>>, active: Vec<bool>, types: &mut Types) -> anyhow::Result<Self> {
        anyhow::ensure!(objects.len() == active.len(), "incomplete WebAssembly object activity mask");
        let mut rows = vec![Vec::new(); objects.len()];
        for (i, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
            rows[i] = types.intern_input(&o.type_info)?;
        }
        Ok(Self { objects, rows, active })
    }

    #[inline]
    pub fn view(&self) -> FinalInputs<'_, 'a> {
        FinalInputs { objects: &self.objects, rows: &self.rows, active: &self.active }
    }

    #[inline]
    pub fn for_layout(&mut self) -> Layout<'_, 'a> {
        Layout { objects: &self.objects, rows: &mut self.rows, active: &self.active }
    }
}

/// Memory placement only needs the activity and objects. It can borrow them
/// independently of the rows that image layout will renumber.
#[derive(Clone, Copy)]
pub struct Activity<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    mask: &'view [bool],
}
impl<'view, 'a> Activity<'view, 'a> {
    pub fn objects(self) -> &'view Vec<Object<'a>> {
        self.objects
    }
    pub fn active(self) -> &'view [bool] {
        self.mask
    }
}

/// Layout can change the output numbering, but cannot reorder input rows.
pub struct Layout<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    rows: &'view mut [Vec<u32>],
    active: &'view Vec<bool>,
}

impl<'view, 'a> Layout<'view, 'a> {
    #[inline]
    pub fn objects(&self) -> &'view Vec<Object<'a>> {
        self.objects
    }

    #[inline]
    pub fn view(&self) -> FinalInputs<'_, 'a> {
        FinalInputs { objects: self.objects, rows: self.rows, active: self.active }
    }

    #[inline]
    pub fn active(&self) -> &'view [bool] {
        self.active
    }

    pub fn activity(&self) -> Activity<'view, 'a> {
        Activity { objects: self.objects, mask: self.active }
    }

    pub fn renumber(&mut self, types: &mut TypeGroups, order: FlatOrder) -> Option<Vec<u32>> {
        let new = types.retain_in_order(order)?;
        remap_rows(self.rows, &new);
        Some(new)
    }
}

#[inline]
fn remap_rows(rows: &mut [Vec<u32>], new: &[u32]) {
    for row in rows {
        for ty in row {
            *ty = new[*ty as usize];
        }
    }
}

/// The active mask is the same allocation that selected the interned rows.
/// Borrowing the two vectors directly keeps this as small as two slices.
///
/// ```compile_fail,E0451
/// use bald_wasm_object::numbering::FinalInputs;
/// fn mix<'v, 'a>(a: FinalInputs<'v, 'a>, b: FinalInputs<'v, 'a>) -> FinalInputs<'v, 'a> {
///     FinalInputs { objects: a.objects(), rows: a.rows(), active: b.active }
/// }
/// ```
#[derive(Clone, Copy)]
pub struct FinalInputs<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    rows: &'view [Vec<u32>],
    active: &'view Vec<bool>,
}

impl<'view, 'a> FinalInputs<'view, 'a> {
    #[inline]
    pub fn objects(self) -> &'view Vec<Object<'a>> {
        self.objects
    }
    #[inline]
    pub fn rows(self) -> &'view [Vec<u32>] {
        self.rows
    }
    #[inline]
    pub fn active(self) -> &'view [bool] {
        self.active
    }
}

/// A relocatable link first inspects live inputs for memory and table policy,
/// then interns them in the same order while selecting canonical definitions.
pub struct Selected<'view, 'a> {
    objects: &'view [Object<'a>],
    live: Vec<(usize, &'view Object<'a>)>,
}

impl<'view, 'a> Selected<'view, 'a> {
    pub fn new(objects: &'view [Object<'a>], active: &[bool]) -> anyhow::Result<Self> {
        anyhow::ensure!(objects.len() == active.len(), "incomplete WebAssembly object activity mask");
        let live = objects.iter().enumerate().filter(|(i, _)| active[*i]).collect();
        Ok(Self { objects, live })
    }

    #[inline]
    pub fn live(&self) -> &[(usize, &'view Object<'a>)] {
        &self.live
    }

    #[inline]
    pub fn intern(self, mut visit: impl FnMut(usize, &'view Object<'a>)) -> anyhow::Result<Partial<'view, 'a>> {
        let mut types = Types::default();
        let mut rows = vec![Vec::new(); self.objects.len()];
        for &(oi, object) in &self.live {
            rows[oi] = types.intern_input(&object.type_info)?;
            visit(oi, object);
        }
        Ok(Partial { selected: self, rows, types: types.finish() })
    }
}

/// A partial plan borrows the objects instead of owning them. The emission
/// pass receives the live list, type groups and index rows together.
pub struct Partial<'view, 'a> {
    selected: Selected<'view, 'a>,
    rows: Vec<Vec<u32>>,
    types: bald_wasm_types::types::TypeGroups,
}

impl<'view, 'a> Partial<'view, 'a> {
    #[inline]
    pub fn live(&self) -> &[(usize, &'view Object<'a>)] {
        self.selected.live()
    }

    #[inline]
    pub fn view(&self) -> PartialInputs<'_, 'a> {
        PartialInputs { objects: self.selected.objects, rows: &self.rows, live: self.live() }
    }

    #[inline]
    pub fn groups(&self) -> &[Vec<u8>] {
        self.types.groups()
    }

    pub fn flat_order(&self) -> FlatOrder {
        self.types.flat_order()
    }

    /// ```compile_fail,E0061
    /// fn mix(numbering:&mut bald_wasm_object::numbering::Partial<'_, '_>){
    ///     numbering.reorder(&[0,1],&[1,0]);
    /// }
    /// ```
    pub fn reorder(&mut self, mut order: FlatOrder) {
        order.complete();
        if let Some(new) = self.types.retain_in_order(order) {
            remap_rows(&mut self.rows, &new);
        }
    }
}

/// A partial writer also needs the existing live list to copy custom sections
/// without scanning inactive objects or looking up the same object twice.
///
/// ```compile_fail,E0451
/// use bald_wasm_object::numbering::PartialInputs;
/// fn mix<'v, 'a>(a: PartialInputs<'v, 'a>, b: PartialInputs<'v, 'a>) -> PartialInputs<'v, 'a> {
///     PartialInputs { objects: a.objects(), rows: b.rows(), live: a.live() }
/// }
/// ```
#[derive(Clone, Copy)]
pub struct PartialInputs<'v, 'a> {
    objects: &'v [Object<'a>],
    rows: &'v [Vec<u32>],
    live: &'v [(usize, &'v Object<'a>)],
}

impl<'v, 'a> PartialInputs<'v, 'a> {
    #[inline]
    pub fn live(self) -> &'v [(usize, &'v Object<'a>)] {
        self.live
    }

    #[inline]
    pub fn objects(self) -> &'v [Object<'a>] {
        self.objects
    }

    #[inline]
    pub fn rows(self) -> &'v [Vec<u32>] {
        self.rows
    }
}

//! Local type indices are meaningful only against their own input object.
//! Keep the existing dense rows, but construct and borrow them with that input.

use crate::object::Object;
use bald_wasm_types::types::Types;

/// The original object order and the rows produced while interning its active
/// type groups. No constructor accepts precomputed rows.
pub struct Numbered<'a> {
    objects: Vec<Object<'a>>,
    rows: Vec<Vec<u32>>,
}

impl<'a> Numbered<'a> {
    pub fn intern(objects: Vec<Object<'a>>, active: &[bool], types: &mut Types) -> anyhow::Result<Self> {
        anyhow::ensure!(objects.len() == active.len(), "incomplete WebAssembly object activity mask");
        let mut rows = vec![Vec::new(); objects.len()];
        for (i, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
            rows[i] = types.intern_input(&o.type_info)?;
        }
        Ok(Self { objects, rows })
    }

    #[inline]
    pub fn view(&self) -> Inputs<'_, 'a> {
        Inputs { objects: &self.objects, rows: &self.rows }
    }

    #[inline]
    pub fn for_layout(&mut self) -> Layout<'_, 'a> {
        Layout { objects: &self.objects, rows: &mut self.rows }
    }
}

/// Layout can change the output numbering, but cannot reorder input rows.
pub struct Layout<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    rows: &'view mut [Vec<u32>],
}

impl<'view, 'a> Layout<'view, 'a> {
    #[inline]
    pub fn objects(&self) -> &'view Vec<Object<'a>> {
        self.objects
    }

    #[inline]
    pub fn view(&self) -> Inputs<'_, 'a> {
        Inputs { objects: self.objects, rows: self.rows }
    }

    #[inline]
    pub fn renumber(&mut self, new: &[u32]) {
        for row in &mut *self.rows {
            for ty in row {
                *ty = new[*ty as usize];
            }
        }
    }
}

/// A patcher cannot be built from one link's objects and another's rows,
/// even when they have equal lengths and lifetimes.
///
/// ```compile_fail,E0451
/// use bald_wasm_object::numbering::Inputs;
/// fn mix<'v, 'a>(a: Inputs<'v, 'a>, b: Inputs<'v, 'a>) -> Inputs<'v, 'a> {
///     Inputs { objects: a.objects(), rows: b.rows() }
/// }
/// ```
#[derive(Clone, Copy)]
pub struct Inputs<'view, 'a> {
    objects: &'view [Object<'a>],
    rows: &'view [Vec<u32>],
}

impl<'view, 'a> Inputs<'view, 'a> {
    #[inline]
    pub fn objects(self) -> &'view [Object<'a>] {
        self.objects
    }

    #[inline]
    pub fn rows(self) -> &'view [Vec<u32>] {
        self.rows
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
        PartialInputs { inputs: Inputs { objects: self.selected.objects, rows: &self.rows }, live: self.live() }
    }

    #[inline]
    pub fn groups(&self) -> &[Vec<u8>] {
        self.types.groups()
    }

    pub fn reorder(&mut self, order: &[u32], new: &[u32]) {
        self.types.retain_in_order(order);
        for row in &mut self.rows {
            for ty in row {
                *ty = new[*ty as usize];
            }
        }
    }
}

/// A partial writer also needs the existing live list to copy custom sections
/// without scanning inactive objects or looking up the same object twice.
#[derive(Clone, Copy)]
pub struct PartialInputs<'v, 'a> {
    inputs: Inputs<'v, 'a>,
    live: &'v [(usize, &'v Object<'a>)],
}

impl<'v, 'a> PartialInputs<'v, 'a> {
    #[inline]
    pub fn live(self) -> &'v [(usize, &'v Object<'a>)] {
        self.live
    }

    #[inline]
    pub fn objects(self) -> &'v [Object<'a>] {
        self.inputs.objects()
    }

    #[inline]
    pub fn rows(self) -> &'v [Vec<u32>] {
        self.inputs.rows()
    }
}

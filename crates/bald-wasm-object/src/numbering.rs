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

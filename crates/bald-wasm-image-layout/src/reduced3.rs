#![allow(dead_code, unused)]
pub struct Object<'a> {
    pub name: &'a str,
}
pub struct Files<'c, 'a> {
    pub objects: &'c [Object<'a>],
}
impl<'c, 'a> Files<'c, 'a> {
    pub fn objects(&self) -> &'c [Object<'a>] {
        self.objects
    }
}
pub struct Input<'c, 'a> {
    pub files: Files<'c, 'a>,
    pub defs: Vec<(&'a str, usize)>,
    pub list: Vec<u32>,
    pub want: bool,
}
pub fn find(objects: &[Object<'_>], defs: &[(&str, usize)], i: usize) -> usize {
    if i < objects.len() { defs.len() } else { i }
}
pub fn other(n: usize) -> bool {
    n > 3
}

/// A closure over a slice of objects with borrowed names, alive across `||`.
pub fn a(objects: &[Object<'_>], want: bool, n: usize) -> usize {
    let resolve = |i: usize| if i < objects.len() { i } else { 0 };
    let e = want || other(n);
    resolve(n) + usize::from(e)
}
/// The same, with the slice out of a struct.
pub fn b(input: Input<'_, '_>, n: usize) -> usize {
    let Input { ref files, ref defs, ref list, want } = input;
    let objects = files.objects();
    let resolve = |i: usize| find(objects, defs, i);
    let e = want || !list.is_empty() || other(n);
    resolve(n) + usize::from(e)
}
/// With a closure in the closure.
pub fn c(input: Input<'_, '_>, n: usize) -> usize {
    let Input { ref files, ref defs, ref list, want } = input;
    let objects = files.objects();
    let resolve = |i: usize| list.first().map_or_else(|| find(objects, defs, i), |&x| x as usize);
    let e = want || !list.is_empty() || other(n);
    resolve(n) + usize::from(e)
}
/// With names borrowed for the same time as the slice.
pub fn d<'a>(objects: &'a [Object<'a>], defs: &[(&'a str, usize)], want: bool, n: usize) -> usize {
    let resolve = |i: usize| find(objects, defs, i);
    let e = want || other(n);
    resolve(n) + usize::from(e)
}

pub struct Rows<'v, 'a> {
    objects: &'v Vec<Object<'a>>,
    rows: &'v mut [Vec<u32>],
}
pub struct View<'v, 'a> {
    objects: &'v [Object<'a>],
    rows: &'v [Vec<u32>],
}
impl<'v, 'a> Rows<'v, 'a> {
    pub fn view(&self) -> View<'_, 'a> {
        View { objects: self.objects, rows: self.rows }
    }
    pub fn objects(&self) -> &'v Vec<Object<'a>> {
        self.objects
    }
}
impl<'v, 'a> View<'v, 'a> {
    pub fn rows(self) -> &'v [Vec<u32>] {
        self.rows
    }
}
/// Rows out of a view of a struct, alive across `||`, no closure.
pub fn e(rows: Rows<'_, '_>, want: bool, n: usize) -> usize {
    let maps = rows.view().rows();
    let e = want || other(n);
    maps.len() + usize::from(e)
}
/// With a closure over the objects.
pub fn f(rows: Rows<'_, '_>, want: bool, n: usize) -> usize {
    let objects = rows.objects();
    let maps = rows.view().rows();
    let resolve = |i: usize| if i < objects.len() { i } else { 0 };
    let e = want || other(n);
    resolve(maps.len()) + usize::from(e)
}
/// Two borrows of the struct, no closure.
pub fn g(rows: Rows<'_, '_>, want: bool, n: usize) -> usize {
    let objects = rows.objects();
    let maps = rows.view().rows();
    let e = want || other(n);
    objects.len() + maps.len() + usize::from(e)
}
/// `f` through a reference to the struct in a pattern.
pub struct Holder<'v, 'a> {
    pub rows: Rows<'v, 'a>,
    pub defs: Vec<(&'a str, usize)>,
    pub want: bool,
}
pub fn h(input: Holder<'_, '_>, n: usize) -> usize {
    let Holder { ref rows, ref defs, want } = input;
    let objects = rows.objects();
    let maps = rows.view().rows();
    let resolve = |i: usize| find(objects, defs, i);
    let e = want || other(n);
    resolve(maps.len()) + usize::from(e)
}

pub struct Layout<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    rows: &'view mut [Vec<u32>],
    active: &'view Vec<bool>,
}
#[derive(Clone, Copy)]
pub struct Inputs<'view, 'a> {
    objects: &'view Vec<Object<'a>>,
    rows: &'view [Vec<u32>],
    active: &'view Vec<bool>,
}
impl<'view, 'a> Layout<'view, 'a> {
    pub fn objects(&self) -> &'view Vec<Object<'a>> {
        self.objects
    }
    pub fn view(&self) -> Inputs<'_, 'a> {
        Inputs { objects: self.objects, rows: self.rows, active: self.active }
    }
}
impl<'view, 'a> Inputs<'view, 'a> {
    pub fn rows(self) -> &'view [Vec<u32>] {
        self.rows
    }
}
pub fn i(numbering: Layout<'_, '_>, w: bool, x: usize) -> usize {
    let objects = numbering.objects();
    let type_maps = numbering.view().rows();
    let resolve = |r: usize| if r < objects.len() { r } else { 0 };
    let e = w || x > 3;
    resolve(x) + usize::from(e)
}
pub fn j(numbering: Layout<'_, '_>, w: bool, x: usize) -> usize {
    let objects = numbering.objects();
    let type_maps = numbering.view();
    let resolve = |r: usize| if r < objects.len() { r } else { 0 };
    let e = w || x > 3;
    resolve(x) + usize::from(e)
}
pub fn k(numbering: Layout<'_, '_>, w: bool, x: usize) -> usize {
    let type_maps = numbering.view().rows();
    let e = w || x > 3;
    x + usize::from(e)
}

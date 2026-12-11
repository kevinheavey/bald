//! Code bodies exclude imports. Function indices include them, even in table entries.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BodyIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct TypeIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct TableSlot(pub u32);

impl BodyIndex {
    pub fn function(self, imports: u32) -> FunctionIndex {
        FunctionIndex(imports + self.0)
    }
}

impl FunctionIndex {
    pub fn body(self, imports: u32) -> Option<BodyIndex> {
        self.0.checked_sub(imports).map(BodyIndex)
    }
}

/// Keep the origin in the existing Option discriminant. Outgrown bodies
/// retain their original index because the old slot becomes a thunk.
#[derive(Clone, Copy)]
pub enum Placement {
    Retained(BodyIndex),
    Appended(BodyIndex),
}

impl Placement {
    pub fn index(self) -> BodyIndex {
        match self {
            Self::Retained(index) | Self::Appended(index) => index,
        }
    }
}

const _: () = assert!(size_of::<Option<Placement>>() == size_of::<Option<u32>>());

#[test]
fn imported_functions_have_no_body() {
    assert_eq!(FunctionIndex(2).body(3), None);
    assert_eq!(FunctionIndex(3).body(3), Some(BodyIndex(0)));
    assert_eq!(BodyIndex(7).function(3), FunctionIndex(10));
}

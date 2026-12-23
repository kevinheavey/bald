use bald_macho_incr_state::{IncrState, ObjectState};

pub fn object(name: impl Into<String>) -> ObjectState {
    ObjectState {
        name: name.into(),
        commons: 0,
        atoms: Vec::new(),
        refs: Vec::new(),
        selector_refs: Default::default(),
        dead_refs: Vec::new(),
        weak_refs: Vec::new(),
        weak_copies: Vec::new(),
        tentative: Vec::new(),
    }
}

pub fn state(uuid: [u8; 16]) -> IncrState {
    IncrState {
        uuid,
        optional_dylibs: Vec::new(),
        left_out_dylibs: Vec::new(),
        strings_used: 0,
        object_bytes: 0,
        has_weak_exports: false,
        has_weak_dylib_exports: false,
        has_weak_rust_dylib_exports: false,
        sections: Vec::new(),
        imports: Vec::new(),
        local_got: Vec::new(),
        local_symbol_slots: Default::default(),
        globals: Vec::new(),
        objects: Vec::new(),
    }
}

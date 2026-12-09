//! The accessor methods `bald_global_table`'s rows and views share, written
//! once as macros over a view-returning method.

/// Getters that read through a read-only view of the same global.
#[macro_export]
macro_rules! read_through {
    ($view:ident; $(fn $name:ident(&self $(, $arg:ident: $ty:ty)*) -> $ret:ty;)*) => {
        $(#[inline] pub fn $name(&self $(, $arg: $ty)*) -> $ret { self.$view().$name($($arg),*) })*
    };
}

/// The getters, for a type with a method giving its read-only view.
#[macro_export]
macro_rules! getters_via {
    ($view:ident) => {
        $crate::read_through! { $view;
            fn def(&self) -> Definition;
            fn resolution(&self) -> (Definition, SymbolValue, u8);
            fn symbol_value(&self) -> SymbolValue;
            fn rank(&self) -> u8;
            fn undef_type(&self) -> u8;
            fn tls(&self) -> u8;
            fn lost_copy(&self) -> LostCopy;
            fn version_alias(&self) -> bool;
            fn variant_cc(&self) -> bool;
            fn unique(&self) -> UniqueState;
            fn visibility(&self) -> u8;
            fn value(&self) -> Option<u64>;
            fn name(&self) -> &'link [u8];
            fn strong_ref(&self) -> Option<StrongReference>;
            fn is_undefined_weak(&self) -> bool;
            fn is_unbound_weak(&self) -> bool;
            fn strong_reference(&self) -> Option<StrongReference>;
            fn unresolved_binding(&self) -> u8;
            fn unresolved_type(&self) -> u8;
            fn archive_visibility(&self) -> Option<u8>;
            fn common_type(&self, lld: bool) -> u8;
            fn defined_info(&self, st_info: u8) -> u8;
            fn to_record(&self) -> Global<'link>;
        }
    };
}

/// Setters that write through a writable view of the same global.
#[macro_export]
macro_rules! write_through {
    ($view:ident; $(fn $name:ident(&mut self $(, $arg:ident: $ty:ty)*);)*) => {
        $(#[inline] pub fn $name(&mut self $(, $arg: $ty)*) { self.$view().$name($($arg),*) })*
    };
}

/// The accessors of a row (`Global`), through views of its own fields.
#[macro_export]
macro_rules! row_accessors {
    () => {
        $crate::getters_via!(view);
        $crate::write_through! { view_mut;
            fn set_def(&mut self, def: Definition);
            fn set_resolution(&mut self, def: Definition, value: SymbolValue, rank: u8);
            fn set_symbol_value(&mut self, value: SymbolValue);
            fn set_rank(&mut self, rank: u8);
            fn set_undef_type(&mut self, undef_type: u8);
            fn set_visibility(&mut self, visibility: u8);
            fn set_tls(&mut self, tls: u8);
            fn set_lost_copy(&mut self, lost_copy: LostCopy);
            fn set_version_alias(&mut self, version_alias: bool);
            fn set_variant_cc(&mut self, variant_cc: bool);
            fn set_unique(&mut self, unique: UniqueState);
            fn set_name(&mut self, name: &'link [u8]);
            fn set_strong_ref(&mut self, reference: Option<StrongReference>);
            fn set_unresolved_type(&mut self, kind: u8);
            fn hide_archive(&mut self);
        }
    };
}

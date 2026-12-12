#![forbid(unsafe_code)]
//! wasm-ld's signature variants of a function name, as its one-pass symbol
//! processing makes them, for replaying which lazy members it extracts.

/// A function symbol of a name that objects define with more than one
/// signature: its object, its position among that object's symbols, its
/// signature's class among the name's signatures and whether it is called
/// directly. Sorted by object and position.
#[derive(Clone, Copy, serde::Serialize)]
pub struct Variant {
    pub file: u32,
    pub position: u32,
    pub class: u32,
    pub called: bool,
}

/// A wasm-ld symbol variant of a name: undefined (weak, called directly) or
/// defined (weak), with its signature class.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Undefined { weak: bool, called: bool },
    Defined { weak: bool },
}

/// wasm-ld's variants of a name defined with more than one signature, and
/// the one its symbol table holds. A definition that only meets a variant
/// other than the table's becomes the table's symbol without filling that
/// variant when it is weak, so the name can be undefined again after a
/// definition, and a later lazy member that offers it is extracted.
#[derive(Default)]
pub struct Variants {
    variants: Vec<(u32, Binding)>,
    primary: usize,
}
impl Variants {
    pub fn add(&mut self, class: u32, called: bool, definition: bool, weak: bool) {
        let new = if definition { Binding::Defined { weak } } else { Binding::Undefined { weak, called } };
        let Some(&(primary_class, primary)) = self.variants.get(self.primary) else {
            self.variants.push((class, new));
            self.primary = self.variants.len() - 1;
            return;
        };
        let find = |variants: &mut Vec<(u32, Binding)>| match variants.iter().position(|&(c, _)| c == class) {
            Some(found) => (found, false),
            None => {
                variants.push((class, new));
                (variants.len() - 1, true)
            }
        };
        match primary {
            // Neither defined nor called directly: no signature to keep.
            Binding::Undefined { called: false, .. } if definition || (called && primary_class != class) => {
                self.variants[self.primary] = (class, new);
            }
            Binding::Undefined { weak: was_weak, called: was_called } if !definition => {
                if called && primary_class != class {
                    find(&mut self.variants);
                }
                self.variants[self.primary].1 =
                    Binding::Undefined { weak: was_weak && weak, called: was_called || called };
            }
            Binding::Defined { .. } if !definition => {
                if called && primary_class != class {
                    find(&mut self.variants);
                }
            }
            Binding::Undefined { .. } | Binding::Defined { .. } => {
                // wasm-ld checks whether the definition replaces the table's
                // symbol, not the variant it matches. A weak definition never
                // replaces a defined one, and two strong ones are a duplicate
                // the link reports.
                let replace = matches!(primary, Binding::Undefined { .. }) || !weak;
                if primary_class == class {
                    if replace {
                        self.variants[self.primary] = (class, new);
                    }
                } else {
                    let (variant, added) = find(&mut self.variants);
                    if !added && replace {
                        self.variants[variant] = (class, new);
                    }
                    self.primary = variant;
                }
            }
        }
    }
    /// Whether the table's symbol is a strong undefined one, which a lazy
    /// member offering the name extracts.
    pub fn undefined(&self) -> bool {
        matches!(self.variants.get(self.primary), Some((_, Binding::Undefined { weak: false, .. })))
    }
}

#[cfg(test)]
mod tests {
    use super::Variants;

    #[test]
    fn only_a_definition_replacing_the_table_symbol_fills_its_variant() {
        // Called as class 0, then defined weakly as class 1 and as class 0.
        let mut weak = Variants::default();
        weak.add(0, true, false, false);
        weak.add(1, false, true, true);
        assert!(!weak.undefined());
        weak.add(0, false, true, true);
        assert!(weak.undefined());
        // A strong definition replaces the weak one and fills the variant.
        let mut strong = Variants::default();
        strong.add(0, true, false, false);
        strong.add(1, false, true, true);
        strong.add(0, false, true, false);
        assert!(!strong.undefined());
        // An uncalled reference keeps no signature for a definition to miss.
        let mut uncalled = Variants::default();
        uncalled.add(0, false, false, false);
        uncalled.add(1, false, true, true);
        uncalled.add(0, false, true, true);
        assert!(!uncalled.undefined());
    }
}

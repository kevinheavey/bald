#![forbid(unsafe_code)]
//! wasm-ld's signature variants of a function name, as its one-pass symbol
//! processing makes them, for replaying which lazy members it extracts.

/// A function symbol of a name that objects define with more than one
/// signature: its object, its position among that object's symbols, its
/// signature's class among the name's signatures and whether it is called
/// directly. Sorted by object and position.
#[derive(Clone, Copy)]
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
    variants: Vec<Entry>,
    primary: usize,
}

type Entry = (u32, Binding);

// One incoming symbol can append a signature and update at most one
// existing entry. A direct reference can do both in the same step.
struct Update {
    primary: usize,
    append: bool,
    rewrite: Option<(usize, Entry)>,
}

#[inline]
fn transition(
    head: Option<(usize, Entry)>,
    len: usize,
    new @ (class, binding): Entry,
    find: impl FnOnce() -> Option<usize>,
) -> Update {
    let Some((index, (primary_class, primary))) = head else {
        return Update { primary: len, append: true, rewrite: None };
    };
    let mut update = Update { primary: index, append: false, rewrite: None };
    let different = class != primary_class;
    // Neither defined nor called directly: no signature to keep.
    if matches!(primary, Binding::Undefined { called: false, .. })
        && (matches!(binding, Binding::Defined { .. })
            || (different && matches!(binding, Binding::Undefined { called: true, .. })))
    {
        update.rewrite = Some((index, new));
        return update;
    }

    match binding {
        Binding::Undefined { weak, called } => {
            update.append = called && different && find().is_none();
            if let Binding::Undefined { weak: was_weak, called: was_called } = primary {
                let merged = Binding::Undefined { weak: was_weak && weak, called: was_called || called };
                update.rewrite = Some((index, (primary_class, merged)));
            }
        }
        Binding::Defined { weak } => {
            // wasm-ld checks replacement against the table symbol, not
            // the matching signature. A weak definition can select an
            // existing undefined variant without filling it.
            let replace = matches!(primary, Binding::Undefined { .. }) || !weak;
            if let Some(target) = if different { find() } else { Some(index) } {
                update.primary = target;
                if replace {
                    update.rewrite = Some((target, new));
                }
            } else {
                update.primary = len;
                update.append = true;
            }
        }
    }
    update
}

impl Variants {
    pub fn add(&mut self, class: u32, called: bool, definition: bool, weak: bool) {
        let binding = if definition { Binding::Defined { weak } } else { Binding::Undefined { weak, called } };
        let head = self.variants.get(self.primary).copied().map(|entry| (self.primary, entry));
        let update = transition(head, self.variants.len(), (class, binding), || {
            self.variants.iter().position(|&(c, _)| c == class)
        });
        if update.append {
            self.variants.push((class, binding));
        }
        if let Some((index, entry)) = update.rewrite {
            self.variants[index] = entry;
        }
        self.primary = update.primary;
    }

    /// Whether the table's symbol is a strong undefined one, which a lazy
    /// member offering the name extracts.
    pub fn undefined(&self) -> bool {
        matches!(self.variants.get(self.primary), Some((_, Binding::Undefined { weak: false, .. })))
    }
}

#[cfg(test)]
mod tests {
    use super::{Binding, Variants};

    #[test]
    fn reselecting_many_classes_preserves_unrelated_calls() {
        let mut table = Variants::default();
        table.add(u32::MAX, false, true, true);
        for class in 0..257 {
            table.add(class, true, false, class % 3 == 0);
        }
        // Each weak definition revives the pending call of just its
        // own class. A strong definition then fills that variant.
        for class in (0..257).rev() {
            table.add(class, false, true, true);
            assert_eq!(table.variants[table.primary].0, class);
            assert_eq!(table.undefined(), class % 3 != 0);
            table.add(class, false, true, false);
            assert!(!table.undefined());
        }
        for class in 0..257 {
            table.add(class, false, true, true);
            assert!(table.variants[table.primary] == (class, Binding::Defined { weak: false }));
        }
        assert_eq!(table.variants.len(), 258);
    }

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

#[cfg(kani)]
mod proofs;

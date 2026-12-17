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

impl Variant {
    /// The symbol at `position` in `file` of `list`, sorted by file and position.
    pub fn find(list: &[Self], file: usize, position: u32) -> Option<&Self> {
        list.binary_search_by_key(&(file as u32, position), |v| (v.file, v.position)).ok().map(|found| &list[found])
    }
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

/// Signature class of a bitcode symbol in [`MetVariants`]: it has no
/// signature, so it matches every one.
pub const UNTYPED: u32 = u32::MAX;

/// What holds one of [`MetVariants`]' variants: an undefined symbol (called
/// directly or not), or a definition and the file it is in (objects, then
/// bitcode files after them).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Holder {
    Undefined { called: bool },
    Defined { weak: bool, file: u32 },
}

/// wasm-ld's variants of a function name as it meets the name's symbols
/// before LTO, bitcode ones included (SymbolTable::addDefinedFunction and
/// addUndefinedFunction). A bitcode symbol has no signature: it matches the
/// table's symbol whatever its signature, so a bitcode definition is checked
/// for replacement against the table's symbol, and the table's symbol keeps
/// its signature. An untyped table symbol takes the signature of the first
/// native reference that meets it, or of a native definition replacing it.
/// A native definition whose signature differs from the table symbol's
/// becomes a new variant (never a duplicate) or fills the variant of its
/// signature, after a replacement check against the table's symbol.
#[derive(Default)]
pub struct MetVariants {
    variants: Vec<(u32, Holder)>,
    primary: usize,
}

impl MetVariants {
    /// Meet a symbol: `class` is UNTYPED for a bitcode one; `definition` is
    /// its weakness and file. Returns the file of the strong definition the
    /// table held when a strong definition meets it: wasm-ld reports a
    /// duplicate symbol (and the new definition replaces it).
    pub fn add(&mut self, class: u32, called: bool, definition: Option<(bool, u32)>) -> Option<u32> {
        let Some(&(primary_class, primary)) = self.variants.get(self.primary) else {
            let holder = match definition {
                Some((weak, file)) => Holder::Defined { weak, file },
                None => Holder::Undefined { called },
            };
            self.variants.push((class, holder));
            return None;
        };
        let Some((weak, file)) = definition else {
            let index = self.primary;
            // An untyped table symbol takes the reference's signature.
            if primary_class == UNTYPED {
                self.variants[index].0 = class;
            }
            let current = self.variants[index].0;
            if called && class != UNTYPED && current != class {
                if matches!(primary, Holder::Undefined { called: false }) {
                    // An uncalled reference keeps no signature: replaced.
                    self.variants[index].0 = class;
                } else if !self.variants.iter().any(|&(c, _)| c == class) {
                    self.variants.push((class, Holder::Undefined { called: true }));
                }
            }
            if let Holder::Undefined { called: was } = &mut self.variants[index].1 {
                *was |= called;
            }
            return None;
        };
        let new = Holder::Defined { weak, file };
        // An undefined symbol not called directly has no signature to keep.
        let check = !matches!(primary, Holder::Undefined { called: false });
        if check && class != UNTYPED && primary_class != UNTYPED && class != primary_class {
            let Some(target) = self.variants.iter().position(|&(c, _)| c == class) else {
                self.variants.push((class, new));
                self.primary = self.variants.len() - 1;
                return None;
            };
            let (replace, duplicate) = should_replace(primary, weak);
            if replace {
                self.variants[target].1 = new;
            }
            self.primary = target;
            return duplicate;
        }
        let (replace, duplicate) = should_replace(primary, weak);
        if replace {
            let entry = &mut self.variants[self.primary];
            entry.1 = new;
            if class != UNTYPED {
                entry.0 = class;
            }
        }
        duplicate
    }

    /// The name became a LazySymbol (addLazy over a weak undefined one), or
    /// a weak reference met it lazy: it keeps only a signature, which the
    /// definition its extraction adds replaces unchecked.
    pub fn lazy(&mut self, class: Option<u32>) {
        let class = class.or_else(|| self.variants.get(self.primary).map(|&(c, _)| c)).unwrap_or(UNTYPED);
        self.variants = vec![(class, Holder::Undefined { called: false })];
        self.primary = 0;
    }

    /// The files whose definitions the variants hold.
    pub fn holders(&self) -> impl Iterator<Item = u32> + '_ {
        self.variants.iter().filter_map(|&(_, holder)| match holder {
            Holder::Defined { file, .. } => Some(file),
            Holder::Undefined { .. } => None,
        })
    }
}

/// SymbolTable.cpp shouldReplace for a new definition: whether it replaces
/// the table's symbol, and the file of a strong definition it duplicates.
fn should_replace(existing: Holder, weak: bool) -> (bool, Option<u32>) {
    match existing {
        Holder::Undefined { .. } => (true, None),
        Holder::Defined { .. } if weak => (false, None),
        Holder::Defined { weak: true, .. } => (true, None),
        Holder::Defined { weak: false, file } => (true, Some(file)),
    }
}

#[cfg(test)]
mod tests {
    use super::{Binding, Variants};

    #[test]
    fn bitcode_definitions_meet_the_table_symbol() {
        use super::{MetVariants, UNTYPED};
        // Weak native A, strong native B (a new variant, the table's),
        // then strong bitcode: a duplicate of B (seed 244).
        let mut v = MetVariants::default();
        assert_eq!(v.add(0, false, Some((true, 0))), None);
        assert_eq!(v.add(1, false, Some((false, 1))), None);
        assert_eq!(v.add(UNTYPED, false, Some((false, 9))), Some(1));
        // Bitcode typed by a native call, then a strong native definition
        // of another signature: a variant, not a duplicate (seed 20).
        let mut v = MetVariants::default();
        v.add(UNTYPED, false, Some((false, 9)));
        v.add(0, true, None);
        assert_eq!(v.add(1, false, Some((false, 1))), None);
        assert_eq!(v.holders().collect::<Vec<_>>(), [9, 1]);
        // Untyped, the bitcode definition keeps a weak native one out
        // whatever its signature (seed 111).
        let mut v = MetVariants::default();
        v.add(UNTYPED, false, Some((false, 9)));
        assert_eq!(v.add(1, false, Some((true, 1))), None);
        assert_eq!(v.holders().collect::<Vec<_>>(), [9]);
        // A second bitcode definition replaces a weak native variant that
        // became the table's symbol: both bitcode files hold one (seed 155).
        let mut v = MetVariants::default();
        v.add(UNTYPED, false, Some((false, 9)));
        v.add(0, true, None);
        v.add(1, false, Some((true, 1)));
        assert_eq!(v.add(UNTYPED, false, Some((false, 10))), None);
        assert_eq!(v.holders().collect::<Vec<_>>(), [9, 10]);
    }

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

//! The inputs and results of the wasm-ld load-order replay
//! (`bald_wasm_load_order::load_order::order`).
use bald_wasm_load_symbols::Symbols;
use bald_wasm_signature_variants::Variant;

pub struct Input<'x> {
    pub trace: bool,
    /// The command-line objects, which lead the object list in their order.
    pub eager: usize,
    /// For each lazy member, how many command-line objects precede it.
    pub positions: &'x [usize],
    /// Each lazy member's definition IDs in symbol order.
    pub definitions: &'x [&'x [usize]],
    /// The first lazy member defining a name.
    pub provider: &'x dyn Fn(usize) -> Option<usize>,
    /// The object each loaded lazy member became.
    pub members: &'x [Option<usize>],
    /// Each object's global symbols in symbol order.
    pub symbols: &'x Symbols,
    /// The same for each bitcode file.
    pub bitcode: &'x Symbols,
    /// For each command-line bitcode file, which lead the bitcode files, how
    /// many command-line objects and lazy members precede it.
    pub bitcode_positions: &'x [(usize, usize)],
    /// The bitcode file each loaded lazy member became.
    pub bitcode_members: &'x [Option<usize>],
    /// The name each selected lazy member was selected for.
    pub selected_for: &'x [Option<usize>],
    /// Name IDs referenced after the inputs, in wasm-ld's order.
    pub roots: &'x [usize],
    /// Members are loaded only for references in the objects and for `roots`:
    /// there is no bitcode and no stub library.
    pub complete: bool,
    /// LTO objects, parsed after the roots.
    pub generated: &'x [usize],
    pub active: &'x [bool],
    pub names: usize,
    /// Each shared library, in input order.
    pub libraries: &'x [Library],
    /// Function symbols of names defined with more than one signature.
    pub variants: &'x [Variant],
    /// With bitcode: native function symbols of names a bitcode file defines and native
    /// symbols give more than one signature, sorted by object and position, and those
    /// names, whose bitcode symbols are met untyped (see MetVariants). Empty otherwise.
    pub met: &'x [Variant],
    pub met_names: &'x std::collections::HashSet<usize>,
    /// Only for links whose files disagree about what a COMDAT group holds.
    pub groups: Option<&'x Groups>,
}

/// Which COMDAT groups the objects have, numbered over all objects.
#[derive(Default)]
pub struct Groups {
    pub count: usize,
    /// Each object's groups.
    pub objects: Vec<Vec<usize>>,
    /// The group of an object's symbol, by the object and the symbol's index.
    pub members: std::collections::HashMap<(usize, u32), usize>,
}

/// How many command-line objects, lazy members and command-line bitcode
/// files precede a shared library, and the names it defines there. A strong
/// reference after it extracts nothing for them.
pub type Library = ((usize, usize, usize), Vec<usize>);

#[repr(transparent)]
pub struct ParseOrder(pub Vec<usize>);
impl ParseOrder {
    pub fn comdats(&self) -> &[usize] {
        &self.0
    }
}
#[repr(transparent)]
pub struct ListOrder(pub Vec<usize>);
impl ListOrder {
    pub fn layout(&self) -> &[usize] {
        &self.0
    }
    pub fn into_layout(self) -> Vec<usize> {
        self.0
    }
}
impl Order {
    /// An unreached object has no insertion cursor.
    #[inline]
    pub fn object_end_rank(&self, object: usize) -> Option<usize> {
        self.object_end_ranks.get(object).copied().filter(|&rank| rank != usize::MAX)
    }
}
/// Which names each lazy member offered. A member offers its names one by one,
/// and one that is already needed extracts it there: neither that name nor a
/// later one ever becomes a LazySymbol (ObjFile::parseLazy).
pub struct Offers<'x> {
    offered: &'x [usize],
    definitions: &'x [&'x [usize]],
    /// Members extracted while they offered their names, with the name that
    /// extracted them.
    stopped: std::collections::HashMap<usize, usize>,
}
impl<'x> Offers<'x> {
    /// `definitions` is [`Input::definitions`].
    pub fn new(order: &'x Order, definitions: &'x [&'x [usize]]) -> Self {
        let mut whole = vec![false; definitions.len()];
        let mut stopped = std::collections::HashMap::new();
        for &(member, trigger) in &order.extractions {
            match trigger {
                None => whole[member] = true,
                Some(trigger) if !whole[member] => {
                    stopped.insert(member, trigger);
                }
                Some(_) => {}
            }
        }
        Self { offered: &order.offered, definitions, stopped }
    }
    /// How many objects were listed when `member` offered `name`, if it did.
    pub fn listed(&self, member: usize, name: usize) -> Option<usize> {
        let listed = self.offered.get(member).copied().filter(|&listed| listed != usize::MAX)?;
        let offered = self.stopped.get(&member).is_none_or(|trigger| {
            self.definitions[member].iter().take_while(|&offered| offered != trigger).any(|&offered| offered == name)
        });
        offered.then_some(listed)
    }
}
/// Where wasm-ld met a bitcode file: how many objects were listed, and the native object and
/// symbol whose reference extracted it, if one did (the IR definitions follow that symbol).
pub type BitcodeMet = (usize, Option<(usize, usize)>);
/// Order::bitcode_met and Order::bitcode_suspensions, kept together.
pub type BitcodeReplay = (Vec<Option<BitcodeMet>>, Vec<Vec<(usize, usize)>>);
/// Object indices in wasm-ld's parse order, which selects COMDATs, and in its
/// object list order, which lays out the output.
pub struct Order {
    pub symbol_ranks: Vec<usize>,
    /// Each object's insertion cursor, usize::MAX if unreached; see Order::object_end_rank.
    pub object_end_ranks: Vec<usize>,
    pub trace: Vec<Trace>,
    /// Lazy offers (None) and extractions (Some triggering name) in replay order.
    pub extractions: Vec<(usize, Option<usize>)>,
    /// For each lazy member, how many objects were listed when it was
    /// offered; usize::MAX if never offered.
    pub offered: Vec<usize>,
    /// For each bitcode file, where wasm-ld met it, if it did.
    pub bitcode_met: Vec<Option<BitcodeMet>>,
    /// For each bitcode file, its parse's stops to extract a member (its
    /// triggering symbol and how many objects were listed), and if there
    /// were any, (usize::MAX, objects listed) at the end of its parse.
    pub bitcode_suspensions: Vec<Vec<(usize, usize)>>,
    pub parse: ParseOrder,
    pub list: ListOrder,
    /// Definitions that wasm-ld met first although their object is listed
    /// after another definition of the name: the name and the defining
    /// object, which was still being parsed when a member it extracted
    /// defined the name again. Between equally strong definitions, wasm-ld
    /// keeps the one it met first.
    pub first_definitions: Vec<(usize, usize)>,
    /// Each native parse suspended for extraction: object, triggering
    /// symbol and number of already finished objects. This preserves
    /// encounter order without storing a rank per symbol occurrence.
    pub suspensions: Vec<(usize, usize, usize)>,
    /// Names defined again after a definition in a bitcode file, or in a
    /// bitcode file after another definition: the name and the file that
    /// defined it first (an object, or the bitcode file after the objects),
    /// strongly if any did.
    pub contested: Vec<(usize, usize)>,
    pub shared_weak: Vec<(usize, usize)>,
    pub bitcode_parse: Vec<usize>,
    /// Names in Input::met_names: each strong definition wasm-ld reports as a
    /// duplicate (name, file it met, its file), and at the end the files
    /// whose definitions the name's variants hold (objects, then bitcode).
    pub met_duplicates: Vec<(usize, usize, usize)>,
    pub met_holders: Vec<(usize, Vec<usize>)>,
    /// Native and bitcode files in their joint parse chronology (LTO only).
    pub file_parse: Vec<usize>,
    /// Lazy members wasm-ld extracts that the link has not selected, in the
    /// order it extracts them, each with the name that extracts it. A link
    /// selects members once nothing defines a referenced name, so it misses
    /// one whose name another file defines only after the reference.
    pub unselected: Vec<(usize, usize)>,
    /// Selected members that wasm-ld does not extract although another file
    /// defines the name they were selected for: a member it extracts earlier,
    /// which the link had missed, defines it. A member selected for a name
    /// nothing replayed defines, such as a runtime call of LTO code, stays.
    pub unreached: Vec<usize>,
}

/// Trace input symbols before following their archive extractions. File IDs
/// are native objects followed by bitcode inputs; ranges include weak symbols
/// that do not participate in archive selection.
pub enum Trace {
    File(usize),
    Symbols(usize, usize),
    End(usize),
    Lazy(usize),
}

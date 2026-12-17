//! Replay current wasm-ld's one-pass symbol processing to find the order in
//! which it parses and lists objects, and which lazy members it extracts.
//!
//! wasm-ld adds the inputs in command-line order. A file's symbols are
//! processed in symbol order: a definition defines its name, and a strong
//! reference to a name a lazy member provides extracts that member at once.
//! An archive member (or `--start-lib` file) offers its definitions at its own
//! position; a name already strongly referenced extracts it there, and
//! otherwise the first member to offer a name provides it. An extracted member
//! is parsed, and its own extractions resolved, before the file that needed it
//! continues, and objects are listed when their parse finishes. Bitcode files
//! take part in this but are not listed. After the inputs, `-u`, `--export`
//! (in its string set's order), the entry and wrapping references extract
//! members, then LTO objects follow.

//! The replay does not offer every member's names. The first member to offer
//! a name is its first provider, so a reference extracts that provider when
//! it has been offered, and otherwise marks it to check its names when it is.

use bald_wasm_load_symbols::{Symbol, Symbols};
use bald_wasm_signature_variants::{MetVariants, UNTYPED, Variant, Variants};

/// What the replay knows of a name so far.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Name {
    /// Neither defined nor strongly referenced yet.
    Absent,
    /// Strongly referenced but not defined.
    Undefined,
    /// Defined by a shared library or a member this link does not select,
    /// not by a replayed file.
    Provided,
    /// Defined first by this replayed file (an object, or a bitcode file
    /// after the objects).
    Defined(u32),
}
impl Name {
    fn defined(self) -> bool {
        match self {
            Self::Absent | Self::Undefined => false,
            Self::Provided | Self::Defined(_) => true,
        }
    }
    /// Defined without a replayed file, unless a file already defined it.
    fn provide(&mut self) {
        if !matches!(self, Self::Defined(_)) {
            *self = Self::Provided;
        }
    }
}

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
}

/// How many command-line objects, lazy members and command-line bitcode
/// files precede a shared library, and the names it defines there. A strong
/// reference after it extracts nothing for them.
pub type Library = ((usize, usize, usize), Vec<usize>);

#[repr(transparent)]
pub struct ParseOrder(Vec<usize>);
impl ParseOrder {
    pub fn comdats(&self) -> &[usize] {
        &self.0
    }
}
#[repr(transparent)]
pub struct ListOrder(Vec<usize>);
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
/// Where wasm-ld met a bitcode file: how many objects were listed, and the native object and
/// symbol whose reference extracted it, if one did (the IR definitions follow that symbol).
pub type BitcodeMet = (usize, Option<(usize, usize)>);
/// Order::bitcode_met and Order::bitcode_suspensions, kept together.
pub type BitcodeReplay = (Vec<Option<BitcodeMet>>, Vec<Vec<(usize, usize)>>);
/// Object indices in wasm-ld's parse order, which selects COMDATs, and in its
/// object list order, which lays out the output.
pub struct Order {
    pub symbol_ranks: Vec<usize>,
    object_end_ranks: Vec<usize>,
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
    /// defined it first (an object, or the bitcode file after the objects).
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

/// Where an object is in its replayed parse.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parse {
    Unplaced,
    /// Begun, with symbols left to process.
    Open,
    /// Finished and listed.
    Listed,
}

/// A provider can be referenced before its turn, and can extract at
/// most once, even if its own parse refers back to it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Member {
    Waiting,
    Pending,
    Lazy,
    Extracted,
}

impl Member {
    /// A strong reference extracts an offered member immediately.
    fn reference(&mut self) -> bool {
        match self {
            Self::Waiting | Self::Pending => {
                *self = Self::Pending;
                false
            }
            Self::Lazy => true,
            Self::Extracted => false,
        }
    }

    fn begin_offer(&mut self) -> bool {
        let pending = *self == Self::Pending;
        *self = Self::Lazy;
        pending
    }

    /// A definition can leave a directly called signature unfilled even
    /// after the original reference has extracted an earlier provider.
    fn triggers(self, pending: bool, name: Name, variants: Option<impl FnOnce() -> bool>) -> bool {
        if self != Self::Lazy {
            return false;
        }
        if !pending && variants.is_none() {
            return false;
        }
        match name {
            Name::Undefined => pending,
            Name::Defined(_) => variants.is_some_and(|undefined| undefined()),
            Name::Absent | Name::Provided => false,
        }
    }

    fn extract(&mut self) -> bool {
        std::mem::replace(self, Self::Extracted) != Self::Extracted
    }
}

struct Replay<'x, const TRACE: bool> {
    input: &'x Input<'x>,
    state: Vec<Name>,
    members: Vec<Member>,
    /// Open parses: a file (objects, then bitcode files) and its next symbol.
    stack: Vec<(usize, usize)>,
    progress: Vec<Parse>,
    /// Names in Order::contested.
    contested: Vec<bool>,
    next_symbol_rank: usize,
    /// wasm-ld's variants of names in Input::variants.
    variants: std::collections::HashMap<usize, Variants>,
    /// The same for Input::met_names, bitcode symbols included.
    met: std::collections::HashMap<usize, MetVariants>,
    order: Order,
}

impl<const TRACE: bool> Replay<'_, TRACE> {
    fn note_symbol(&mut self, id: usize) {
        if self.order.symbol_ranks[id] == usize::MAX {
            self.order.symbol_ranks[id] = self.next_symbol_rank;
            self.next_symbol_rank += 1;
        }
    }

    /// Parse an object; a selected member's even when it is not active.
    fn begin<const MEMBER: bool>(&mut self, object: usize) {
        if (MEMBER || self.input.active[object]) && self.progress[object] == Parse::Unplaced {
            self.progress[object] = Parse::Open;
            self.order.parse.0.push(object);
            if self.input.bitcode.file_count() != 0 {
                self.order.file_parse.push(object);
            }
            if TRACE {
                self.order.trace.push(Trace::File(object));
            }
            self.stack.push((object, 0));
        }
    }

    fn begin_bitcode(&mut self, file: usize) {
        let objects = self.input.active.len();
        let listed = self.order.list.0.len();
        let met = match self.stack.last() {
            Some(&(outer, next)) if outer < objects => {
                Some((listed, Some((outer, self.input.symbols.get(outer)[next - 1].index as usize))))
            }
            // Within another bitcode file's parse: where that one was met.
            Some(&(outer, _)) => self.order.bitcode_met.get(outer - objects).copied().flatten(),
            None => Some((listed, None)),
        };
        if let Some(slot) = self.order.bitcode_met.get_mut(file) {
            *slot = met;
        }
        self.order.bitcode_parse.push(file);
        self.order.file_parse.push(self.input.active.len() + file);
        if TRACE {
            self.order.trace.push(Trace::File(self.input.active.len() + file));
        }
        self.stack.push((self.input.active.len() + file, 0));
    }

    /// Finish the open parses, innermost first, extracting as they go.
    fn drain(&mut self) {
        let objects = self.input.active.len();
        while let Some((file, next)) = self.stack.last_mut() {
            let symbols = match file.checked_sub(objects) {
                None => self.input.symbols.get(*file),
                Some(bitcode) => self.input.bitcode.get(bitcode),
            };
            let Some(&Symbol { id, index, definition, weak }) = symbols.get(*next) else {
                if TRACE {
                    self.order.trace.push(Trace::End(*file));
                }
                if *file < objects {
                    self.order.object_end_ranks[*file] = self.next_symbol_rank;
                    self.order.list.0.push(*file);
                    self.progress[*file] = Parse::Listed;
                } else if let Some(stops) = self.order.bitcode_suspensions.get_mut(*file - objects)
                    && !stops.is_empty()
                {
                    stops.push((usize::MAX, self.order.list.0.len()));
                }
                self.stack.pop();
                continue;
            };
            let position = *next as u32;
            *next += 1;
            let file = *file;
            if TRACE {
                self.order.trace.push(Trace::Symbols(file, index as usize + 1));
            }
            self.note_symbol(id as usize);
            if !self.input.variants.is_empty()
                && file < objects
                && let Some(&Variant { class, called, .. }) = Variant::find(self.input.variants, file, position)
            {
                self.variants.entry(id as usize).or_default().add(class, called, definition, weak);
            }
            let met_name = !self.input.met_names.is_empty() && self.input.met_names.contains(&(id as usize));
            // A reference that meets a LazySymbol only extracts it or marks
            // it weak: it neither types nor calls it (addUndefinedFunction).
            let lazy = met_name
                && !definition
                && !self.state[id as usize].defined()
                && (self.input.provider)(id as usize).is_some_and(|m| self.members[m] == Member::Lazy);
            if lazy && weak && file < objects {
                // A weak reference retypes the LazySymbol (`lazy->signature`).
                if let Some(found) = Variant::find(self.input.met, file, position) {
                    self.met.entry(id as usize).or_default().lazy(Some(found.class));
                }
            }
            if met_name && !lazy {
                // A bitcode symbol is untyped; an undefined one is called.
                let met = if file < objects {
                    Variant::find(self.input.met, file, position).map(|found| (found.class, found.called))
                } else {
                    Some((UNTYPED, true))
                };
                if let Some((class, called)) = met
                    && let Some(existing) = (self.met.entry(id as usize).or_default()).add(
                        class,
                        called,
                        definition.then_some((weak, file as u32)),
                    )
                {
                    self.order.met_duplicates.push((id as usize, existing as usize, file));
                }
            }
            if definition {
                let id = id as usize;
                if weak && self.state[id] == Name::Provided {
                    self.order.shared_weak.push((file, index as usize));
                    continue;
                }
                if let Name::Defined(first) = self.state[id] {
                    let first = first as usize;
                    if self.progress.get(first) == Some(&Parse::Open) {
                        self.order.first_definitions.push((id, first));
                    }
                    if (file >= objects || (objects..u32::MAX as usize).contains(&first))
                        && !std::mem::replace(&mut self.contested[id], true)
                    {
                        self.order.contested.push((id, first));
                    }
                } else {
                    self.state[id] = Name::Defined(file as u32);
                }
            } else if !weak {
                self.reference(id as usize);
            }
        }
    }

    fn reference(&mut self, id: usize) {
        if self.state[id].defined() {
            return;
        }
        self.state[id] = Name::Undefined;
        if let Some(member) = (self.input.provider)(id)
            && self.members[member].reference()
        {
            self.extract(member, id);
        }
    }

    fn extract(&mut self, member: usize, id: usize) {
        if !self.members[member].extract() {
            return;
        }
        let (objects, listed) = (self.input.active.len(), self.order.list.0.len());
        match self.stack.last() {
            Some(&(file, next)) if file < objects => {
                let trigger = self.input.symbols.get(file)[next - 1].index as usize;
                self.order.suspensions.push((file, trigger, listed));
            }
            Some(&(file, next)) => {
                let trigger = self.input.bitcode.get(file - objects)[next - 1].index as usize;
                self.order.bitcode_suspensions[file - objects].push((trigger, listed));
            }
            None => {}
        }
        self.order.extractions.push((member, Some(id)));
        if let Some(object) = self.input.members[member] {
            self.begin::<true>(object);
        } else if let Some(file) = self.input.bitcode_members[member] {
            self.begin_bitcode(file);
        } else {
            // A member this link does not select still defines its names.
            self.order.unselected.push((member, id));
            for &id in self.input.definitions[member] {
                self.state[id].provide();
            }
        }
    }

    fn offer(&mut self, member: usize) {
        self.order.offered[member] = self.order.list.0.len();
        let pending = self.members[member].begin_offer();
        let has_variants = !self.variants.is_empty();
        for &id in self.input.definitions[member] {
            self.note_symbol(id);
            // addLazy replaces a weak undefined symbol, keeping its signature.
            if self.state[id] == Name::Absent
                && let Some(met) = self.met.get_mut(&id)
            {
                met.lazy(None);
            }
            // Once extracted, the rest of the offer only records symbol
            // ranks. Nested parses cannot change the triggering name.
            let variants = has_variants.then_some(|| self.variants.get(&id).is_some_and(Variants::undefined));
            if self.members[member].triggers(pending, self.state[id], variants) {
                self.extract(member, id);
                self.drain();
            }
        }
        if self.members[member] == Member::Lazy {
            self.order.extractions.push((member, None));
            if TRACE {
                self.order.trace.push(Trace::Lazy(member));
            }
        }
    }
}

pub fn order(input: &Input<'_>) -> Order {
    if input.trace { order_impl::<true>(input) } else { order_impl::<false>(input) }
}
fn order_impl<const TRACE: bool>(input: &Input<'_>) -> Order {
    let objects = input.active.len();
    let mut replay = Replay::<TRACE> {
        input,
        state: vec![Name::Absent; input.names],
        members: vec![Member::Waiting; input.positions.len()],
        stack: Vec::new(),
        progress: vec![Parse::Unplaced; objects],
        contested: vec![false; input.names],
        next_symbol_rank: 0,
        variants: std::collections::HashMap::new(),
        met: std::collections::HashMap::new(),
        order: Order {
            symbol_ranks: vec![usize::MAX; input.names],
            object_end_ranks: vec![usize::MAX; objects],
            trace: Vec::new(),
            extractions: Vec::new(),
            offered: vec![usize::MAX; input.positions.len()],
            bitcode_met: vec![None; input.bitcode.file_count()],
            bitcode_suspensions: vec![Vec::new(); input.bitcode.file_count()],
            parse: ParseOrder(Vec::with_capacity(objects)),
            list: ListOrder(Vec::with_capacity(objects)),
            first_definitions: Vec::new(),
            suspensions: Vec::new(),
            contested: Vec::new(),
            shared_weak: Vec::new(),
            bitcode_parse: Vec::new(),
            met_duplicates: Vec::new(),
            met_holders: Vec::new(),
            file_parse: Vec::new(),
            unselected: Vec::new(),
            unreached: Vec::new(),
        },
    };
    let mut members = 0;
    let mut bitcode = 0;
    let mut libraries = input.libraries.iter().peekable();
    for object in 0..=input.eager {
        // Lazy members, bitcode files and libraries before this object, in
        // their order.
        loop {
            while let Some((_, names)) = libraries
                .next_if(|((objects, lazy, files), _)| *objects <= object && *lazy <= members && *files <= bitcode)
            {
                for &id in names {
                    replay.state[id].provide();
                }
            }
            let member = (members < input.positions.len() && input.positions[members] <= object).then_some(members);
            let file = input.bitcode_positions.get(bitcode).filter(|&&(objects, _)| objects <= object);
            match (member, file) {
                (Some(_), Some(&(_, lazy))) if lazy <= members => {}
                (Some(member), _) => {
                    replay.offer(member);
                    members += 1;
                    continue;
                }
                (None, Some(_)) => {}
                (None, None) => break,
            }
            replay.begin_bitcode(bitcode);
            replay.drain();
            bitcode += 1;
        }
        if object < input.eager {
            replay.begin::<false>(object);
            replay.drain();
        }
    }
    for &id in input.roots {
        if !replay.state[id].defined()
            && let Some(member) = (input.provider)(id)
        {
            replay.extract(member, id);
            replay.drain();
        }
    }
    for &object in input.generated {
        replay.begin::<false>(object);
        replay.drain();
    }
    replay.order.unreached = unreached(input, &replay.members, &replay.state);
    // Objects the replay did not reach keep their relative order.
    for object in 0..objects {
        if replay.progress[object] == Parse::Unplaced {
            replay.order.parse.0.push(object);
            if input.bitcode.file_count() != 0 {
                replay.order.file_parse.push(object);
            }
            replay.order.list.0.push(object);
        }
    }
    // Runtime providers are selected before LTO can expose their references.
    // Keep those the replay did not reach in their original input order,
    // after the files whose chronology it established.
    if replay.order.bitcode_parse.len() < input.bitcode.file_count() {
        let mut parsed = vec![false; input.bitcode.file_count()];
        for &file in &replay.order.bitcode_parse {
            parsed[file] = true;
        }
        for (file, _) in parsed.into_iter().enumerate().filter(|&(_, parsed)| !parsed) {
            replay.order.bitcode_met[file] = Some((replay.order.list.0.len(), None));
            replay.order.bitcode_parse.push(file);
            replay.order.file_parse.push(objects + file);
        }
    }
    if !replay.met.is_empty() {
        let mut holders: Vec<_> =
            (replay.met.iter()).map(|(&id, variants)| (id, variants.holders().map(|f| f as usize).collect())).collect();
        holders.sort_unstable_by_key(|&(id, _)| id);
        replay.order.met_holders = holders;
    }
    replay.order
}

/// Selected members wasm-ld does not extract: those selected for a name
/// another file defines, and then those selected for a name only such
/// members refer to, as the members they extract in turn.
fn unreached(input: &Input<'_>, providers: &[Member], state: &[Name]) -> Vec<usize> {
    use std::collections::HashMap;
    let objects = input.active.len();
    // Each loaded member's file: an object, or a bitcode file after them.
    let file = |member: usize| (input.members[member]).or_else(|| input.bitcode_members[member].map(|f| objects + f));
    let loaded = |member: usize| providers[member] != Member::Extracted && file(member).is_some();
    let mut unreached: Vec<bool> = (0..input.positions.len())
        .map(|m| loaded(m) && input.selected_for[m].is_some_and(|id| state[id].defined()))
        .collect();
    // Members selected for a name no replayed file refers to; usually none.
    let mut waiting: HashMap<usize, Vec<usize>> = HashMap::new();
    for member in (0..unreached.len()).filter(|&m| loaded(m) && !unreached[m]) {
        if let Some(id) = input.selected_for[member].filter(|&id| state[id] == Name::Absent) {
            waiting.entry(id).or_default().push(member);
        }
    }
    if !waiting.is_empty() {
        // How many files that refer to each waiting name are not yet
        // unreached members, and the names each such file refers to. A
        // file that is not a member keeps its names' members.
        let mut members = vec![usize::MAX; objects + input.bitcode_members.len()];
        for member in 0..unreached.len() {
            if let Some(file) = file(member).filter(|&file| file < members.len()) {
                members[file] = member;
            }
        }
        let mut live: HashMap<usize, usize> = HashMap::new();
        let mut pinned = std::collections::HashSet::new();
        let mut refers: HashMap<usize, Vec<usize>> = HashMap::new();
        for (file, &member) in members.iter().enumerate() {
            let symbols = match file.checked_sub(objects) {
                None => input.symbols.get(file),
                Some(bitcode) => input.bitcode.get(bitcode),
            };
            for symbol in symbols.iter().filter(|s| !s.definition && !s.weak) {
                let id = symbol.id as usize;
                if !waiting.contains_key(&id) {
                } else if member == usize::MAX {
                    pinned.insert(id);
                } else {
                    *live.entry(id).or_default() += 1;
                    refers.entry(file).or_default().push(id);
                }
            }
        }
        let mut gone: Vec<usize> = (0..unreached.len()).filter(|&m| unreached[m]).collect();
        while let Some(member) = gone.pop() {
            for &id in file(member).and_then(|file| refers.get(&file)).into_iter().flatten() {
                let count = live.get_mut(&id).expect("counted referrer");
                *count -= 1;
                if *count == 0 && !pinned.contains(&id) {
                    for &waiting in &waiting[&id] {
                        if !std::mem::replace(&mut unreached[waiting], true) {
                            gone.push(waiting);
                        }
                    }
                }
            }
        }
    }
    (0..unreached.len()).filter(|&m| unreached[m]).collect()
}

#[cfg(test)]
mod tests {
    include!("../tests/unit/load_order.rs");
}

#[cfg(kani)]
mod proofs;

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

use bald_wasm_load_order_types::{Input, ListOrder, Order, ParseOrder, Trace};
use bald_wasm_load_symbols::Symbol;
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
    /// after the objects), weakly or not; a strong definition replaces a
    /// weak one.
    Defined(u32, bool),
}
impl Name {
    fn defined(self) -> bool {
        match self {
            Self::Absent | Self::Undefined => false,
            Self::Provided | Self::Defined(..) => true,
        }
    }
    /// Defined without a replayed file, unless a file already defined it.
    fn provide(&mut self) {
        if !matches!(self, Self::Defined(..)) {
            *self = Self::Provided;
        }
    }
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
            Name::Defined(..) => variants.is_some_and(|undefined| undefined()),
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
    /// The length of Order::contested once it lists the name, or 0.
    contested: Vec<u32>,
    /// For each name, the first file whose parse is or was open while it had
    /// a grouped definition of the name left to process. Empty until needed.
    claimed: Vec<u32>,
    /// How many of the outermost open parses `claimed` covers.
    claims: usize,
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
            let Some(&Symbol { id, index, definition, weak, grouped }) = symbols.get(*next) else {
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
                self.claims = self.claims.min(self.stack.len());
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
                if let Name::Defined(first, first_weak) = self.state[id] {
                    let first = first as usize;
                    if self.progress.get(first) == Some(&Parse::Open) {
                        self.order.first_definitions.push((id, first));
                    }
                    if (file >= objects || (objects..u32::MAX as usize).contains(&first)) && self.contested[id] == 0 {
                        self.order.contested.push((id, first));
                        self.contested[id] = self.order.contested.len() as u32;
                    }
                    if first_weak && !weak {
                        self.state[id] = Name::Defined(file as u32, false);
                        if let Some(entry) = (self.contested[id] as usize).checked_sub(1) {
                            self.order.contested[entry].1 = file;
                        }
                    }
                } else if grouped && self.stack.len() > 1 && self.claimed_outside(id, file) {
                    if !weak {
                        self.reference(id);
                    }
                } else {
                    self.state[id] = Name::Defined(file as u32, weak);
                }
            } else if !weak {
                self.reference(id as usize);
            }
        }
    }

    /// Whether a file whose parse waits for `file`'s has a grouped definition
    /// of the name, still to be processed. wasm-ld gives a file its COMDAT
    /// groups before it processes the symbols, so `file`'s copy is discarded
    /// and only refers to the name.
    fn claimed_outside(&mut self, id: usize, file: usize) -> bool {
        self.claimed.resize(self.input.names, u32::MAX);
        let waiting = self.stack.len() - 1;
        for &(outer, next) in self.stack.get(self.claims..waiting).unwrap_or_default() {
            let symbols = match outer.checked_sub(self.input.active.len()) {
                None => self.input.symbols.get(outer),
                Some(bitcode) => self.input.bitcode.get(bitcode),
            };
            for symbol in symbols.iter().skip(next).filter(|symbol| symbol.grouped) {
                let claim = &mut self.claimed[symbol.id as usize];
                if *claim == u32::MAX {
                    *claim = outer as u32;
                }
            }
        }
        self.claims = self.claims.max(waiting);
        ![u32::MAX, file as u32].contains(&self.claimed[id])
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
        contested: vec![0; input.names],
        claimed: Vec::new(),
        claims: 0,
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
                    replay.note_symbol(id);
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
        // The waiting names each member refers to, and the members that refer
        // to each. A file that is not a member keeps its names' members.
        let mut members = vec![usize::MAX; objects + input.bitcode_members.len()];
        for member in 0..unreached.len() {
            if let Some(file) = file(member).filter(|&file| file < members.len()) {
                members[file] = member;
            }
        }
        let mut pinned = std::collections::HashSet::new();
        let mut referrers: HashMap<usize, Vec<usize>> = HashMap::new();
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
                    referrers.entry(id).or_default().push(member);
                    refers.entry(member).or_default().push(id);
                }
            }
        }
        // Members selected for what `member` refers to.
        let extracted = |member: usize| {
            refers.get(&member).into_iter().flatten().flat_map(|id| &waiting[id]).copied().collect::<Vec<_>>()
        };
        // Drop all that these members extract in turn. Then put back what a
        // file that is left refers to: members can refer to each other.
        let mut gone: Vec<usize> = (0..unreached.len()).filter(|&m| unreached[m]).collect();
        let mut dropped = Vec::new();
        while let Some(member) = gone.pop() {
            for next in extracted(member) {
                if !std::mem::replace(&mut unreached[next], true) {
                    dropped.push(next);
                    gone.push(next);
                }
            }
        }
        let needed = |&member: &usize| {
            let id = input.selected_for[member].expect("waiting for a name");
            pinned.contains(&id) || referrers[&id].iter().any(|&referrer| !unreached[referrer])
        };
        let mut kept: Vec<usize> = dropped.iter().copied().filter(needed).collect();
        while let Some(member) = kept.pop() {
            if std::mem::replace(&mut unreached[member], false) {
                kept.extend(extracted(member));
            }
        }
    }
    (0..unreached.len()).filter(|&m| unreached[m]).collect()
}

#[cfg(test)]
mod tests;

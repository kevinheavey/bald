//! Selection depends on the argument and symbol orders, before GC.
//! Object indices identify occurrences, even for equal bytes or repeated paths.

use crate::{Error, Exports, Mode, Name, Object, Operand, Strength};
use std::collections::{BTreeMap, BTreeSet};

type Providers<'a> = BTreeMap<Name<'a>, usize>;

#[derive(Default)]
struct Selection<'a> {
    order: Vec<usize>,
    loaded: BTreeSet<usize>,
    // Maximum strength and the position where a provider first became available.
    defined: BTreeMap<Name<'a>, (Strength, usize)>,
    tls: BTreeMap<Name<'a>, bool>,
    groups: BTreeMap<Name<'a>, Exports<'a>>,
    needed: BTreeSet<Name<'a>>,
}

impl<'a> Selection<'a> {
    fn take(&mut self, i: usize, obj: &Object<'a>) -> Result<(), Error> {
        for &(name, tls) in &obj.tls {
            if self.tls.insert(name, tls).is_some_and(|old| old != tls) {
                let name = String::from_utf8_lossy(name);
                return Err(Error::Unsupported(format!("inconsistent TLS class for {name:?}")));
            }
        }
        // Identical export sets preserve the names available for extraction.
        // Leave the actual owner and its byte/field checks to group selection.
        let mut discarded = BTreeSet::new();
        for (&signature, exports) in &obj.groups {
            if let Some(first) = self.groups.get(signature) {
                if first != exports {
                    return Err(Error::Unsupported(format!(
                        "different exports for COMDAT {:?}",
                        String::from_utf8_lossy(signature)
                    )));
                }
                discarded.extend(exports.keys().copied());
            } else {
                self.groups.insert(signature, exports.clone());
            }
        }
        for &(name, rank) in &obj.definitions {
            if discarded.contains(name) {
                continue;
            }
            let (previous, _) = self.defined.entry(name).or_insert((Strength::Weak, self.order.len()));
            if *previous == Strength::Strong && rank == Strength::Strong {
                let name = String::from_utf8_lossy(name);
                return Err(Error::Contradiction(format!("duplicate strong definition {name:?}")));
            }
            *previous = (*previous).max(rank);
            self.needed.remove(name);
        }
        self.needed.extend(obj.demands.iter().copied().filter(|name| !self.defined.contains_key(name)));
        self.loaded.insert(i);
        self.order.push(i);
        Ok(())
    }

    fn eligible(&self, obj: &Object<'_>, mode: Mode) -> bool {
        // GNU also seeks a concrete strong provider for a common symbol.
        // Another common or a weak definition is not such a provider.
        obj.definitions.iter().any(|(name, rank)| {
            self.needed.contains(name)
                || mode != Mode::BaldLld
                    && *rank == Strength::Strong
                    && matches!(self.defined.get(name), Some((Strength::Common, _)))
        })
    }

    // GNU continues the current pass before rescanning earlier members.
    // Revisit a whole group only after finishing its last operand. Every
    // nonfinal pass selects at least one previously unloaded occurrence.
    fn gnu(&mut self, mode: Mode, operands: &[Operand], objects: &[Object<'a>]) -> Result<(), Error> {
        for block in operands.chunk_by(|a, b| a.group.is_some() && a.group == b.group) {
            let initial = self.order.len();
            loop {
                let before_group = self.order.len();
                for op in block {
                    loop {
                        let before_file = self.order.len();
                        for i in op.objects.clone() {
                            if !self.loaded.contains(&i) && (!op.lazy || self.eligible(&objects[i], mode)) {
                                self.take(i, &objects[i])?;
                            }
                        }
                        if !op.lazy || before_file == self.order.len() {
                            break;
                        }
                    }
                }
                if block.len() == 1 || before_group == self.order.len() {
                    break;
                }
                if mode == Mode::BaldGnu && before_group != initial && block.windows(2).any(|p| p[0].lazy && !p[1].lazy)
                {
                    return Err(Error::Unsupported("rescan across interleaved direct arguments".into()));
                }
            }
        }
        Ok(())
    }

    // Positional lookup takes priority, including later weak providers
    // and repeated archives. Only remaining demands can use this extension.
    fn backward(&mut self, mode: Mode, operands: &[Operand], objects: &[Object<'a>]) -> Result<(), Error> {
        if self.needed.is_empty() {
            return Ok(());
        }
        let mut providers = BTreeMap::<Name<'a>, Vec<usize>>::new();
        for (i, obj) in objects.iter().enumerate().filter(|(i, _)| !self.loaded.contains(i)) {
            for &(name, _) in &obj.definitions {
                providers.entry(name).or_default().push(i);
            }
        }
        let next = |state: &Self| {
            let mut candidates = state.needed.iter().copied().filter(|name| providers.contains_key(name));
            let first = candidates.next();
            if candidates.next().is_some() {
                return Err(Error::Unsupported("competing backward archive demands".into()));
            }
            Ok(first)
        };
        let Some(name) = next(self)? else { return Ok(()) };
        if mode == Mode::Gnu {
            return Err(Error::Unsupported(format!("backward archive demand {:?}", String::from_utf8_lossy(name))));
        }
        let Some(at) = self.order.iter().position(|&i| objects[i].demands.contains(&name)) else {
            return Err(Error::Unsupported("unidentified backward archive requester".into()));
        };
        // One serial dependency chain, with no interleaving forward pulls.
        // More general fallback placement can depend on groups, earlier
        // direct arguments or other pending requests.
        let requester = self.order[at];
        let first = providers[name][0];
        let explicit = |i| operands.iter().any(|op| !op.lazy && op.objects.contains(&i));
        if operands.iter().any(|op| op.group.is_some())
            || explicit(requester) && self.order[..at].iter().any(|&i| i < first)
            || self.order[at + 1..].iter().any(|&i| !explicit(i) || !objects[i].demands.is_empty())
        {
            return Err(Error::Unsupported("interleaved backward archive request".into()));
        }
        let boundary = self.order.len();
        let mut current = first;
        loop {
            let obj = &objects[current];
            if current >= requester
                || obj
                    .definitions
                    .iter()
                    .any(|(name, rank)| *rank == Strength::Common || self.defined.contains_key(name))
            {
                return Err(Error::Unsupported("nonisolated backward archive demand".into()));
            }
            self.take(current, obj)?;
            let Some(name) = next(self)? else { break };
            let [i] = providers[name].as_slice() else {
                return Err(Error::Unsupported("competing providers in backward archive chain".into()));
            };
            current = *i;
        }
        let pulled = self.order.len() - boundary;
        self.order[at + 1..].rotate_right(pulled);
        Ok(())
    }

    // LLD consults previously seen lazy definitions immediately, in the
    // referring object's symbol order. Use an explicit stack for long chains.
    fn demand(&mut self, names: &[Name<'a>], providers: &Providers<'a>, objects: &[Object<'a>]) -> Result<(), Error> {
        let mut pending: Vec<_> = names.iter().rev().copied().collect();
        while let Some(name) = pending.pop() {
            if self.needed.contains(name)
                && let Some(&i) = providers.get(name)
            {
                self.take(i, &objects[i])?;
                pending.extend(objects[i].demands.iter().rev().copied());
            }
        }
        Ok(())
    }

    fn place_lazy(&mut self, start: usize, objects: &[Object<'a>], ordered: bool) -> Result<(), Error> {
        let batch = &mut self.order[start..];
        if !ordered && !batch.is_sorted() {
            // Extraction can discover members in the reverse of their
            // placement order. Reordering cannot change the available names
            // for a shared COMDAT signature: take() has already required
            // identical export sets. Group selection and field validation
            // must still check the actual winner in placement order.
            let mut names = BTreeMap::new();
            for &i in batch.iter() {
                let obj = &objects[i];
                for &(name, _) in &obj.definitions {
                    // Reordering weak copies cannot displace a winner from before this batch.
                    if matches!(self.defined.get(name), Some((Strength::Weak, first)) if *first < start) {
                        continue;
                    }
                    if let Some(previous) = names.insert(name, i) {
                        let same_group = obj.groups.iter().any(|(signature, exports)| {
                            exports.contains_key(name) && objects[previous].groups.get(signature) == Some(exports)
                        });
                        if !same_group {
                            return Err(Error::Unsupported("overlapping providers in reordered lazy members".into()));
                        }
                    }
                }
            }
            batch.sort_unstable();
        }
        Ok(())
    }

    // Each admitted member starts its own placement batch. Include
    // earlier lazy members pulled by this member, in archive occurrence
    // order, without moving them across a previous independent demand.
    // A direct object or whole-archive member always precedes its pulls.
    fn lld(
        &mut self,
        operands: &[Operand],
        objects: &[Object<'a>],
        entry: Option<Name<'a>>,
        rules: Option<&'a bald_validate_paths::symbols::Rules>,
        mut dsos: Option<&mut crate::dynamic::Scope<'a>>,
    ) -> Result<(), Error> {
        // A DSO reference to a lazy name, like wrapping, requires the
        // ordered LLD walk. Even weak references change placement and
        // COMDAT ownership, though only strong references can pull.
        let ordered = rules.is_some_and(|r| r.wrappers().next().is_some())
            || dsos.as_ref().is_some_and(|d| {
                operands
                    .iter()
                    .filter(|op| op.lazy)
                    .flat_map(|op| &objects[op.objects.clone()])
                    .flat_map(|obj| &obj.definitions)
                    .any(|(n, _)| d.names.requirements.get(n).is_some_and(|uses| uses.contains(&None)))
            });
        let mut providers = Providers::new();
        for (pos, op) in operands.iter().enumerate() {
            if let Some(dsos) = dsos.as_deref_mut() {
                let start = self.order.len();
                for name in dsos.names.pulls(pos, start) {
                    if providers.contains_key(name) && !self.defined.contains_key(name) {
                        self.needed.insert(name);
                        self.demand(&[name], &providers, objects)?;
                    }
                }
                self.place_lazy(start, objects, ordered)?;
            }
            for i in op.objects.clone() {
                let obj = &objects[i];
                if op.lazy && !self.eligible(obj, Mode::BaldLld) {
                    for &(name, _) in &obj.definitions {
                        providers.entry(name).or_insert(i);
                    }
                } else {
                    if op.lazy
                        && let Some(d) = dsos.as_deref_mut()
                    {
                        let owed = obj.definitions.iter().map(|d| d.0).filter(|n| self.needed.contains(n));
                        d.names.forward(pos, i, owed);
                    }
                    let first = self.order.len() + usize::from(!op.lazy);
                    self.take(i, obj)?;
                    self.demand(&obj.demands, &providers, objects)?;
                    self.place_lazy(first, objects, ordered)?;
                }
            }
        }
        for (original, wrapper) in rules.into_iter().flat_map(|r| r.wrappers()) {
            if (self.defined.contains_key(original)
                || providers.contains_key(original)
                || self.needed.contains(original))
                && !self.defined.contains_key(wrapper)
            {
                self.needed.insert(wrapper);
                let start = self.order.len();
                self.demand(&[wrapper], &providers, objects)?;
                self.place_lazy(start, objects, ordered)?;
            }
        }
        // Unlike GNU, the LLD driver forces the entry after regular inputs.
        if let Some(entry) = entry
            && !self.defined.contains_key(entry)
        {
            self.needed.insert(entry);
            let start = self.order.len();
            self.demand(&[entry], &providers, objects)?;
            self.place_lazy(start, objects, ordered)?;
        }
        Ok(())
    }
}

pub(super) fn order<'a>(
    mode: Mode,
    operands: &[Operand],
    objects: &[Object<'a>],
    entry: Option<Name<'a>>,
    rules: Option<&'a bald_validate_paths::symbols::Rules>,
    dsos: Option<&mut crate::dynamic::Scope<'a>>,
) -> Result<Vec<usize>, Error> {
    let mut selection = Selection::default();
    selection.needed.extend(rules.into_iter().flat_map(|r| &r.roots).map(Vec::as_slice));
    match mode {
        Mode::Gnu | Mode::BaldGnu | Mode::PartialGnu => {
            selection.needed.extend(entry);
            selection.gnu(mode, operands, objects)?;
            if mode != Mode::PartialGnu {
                selection.backward(mode, operands, objects)?;
            }
        }
        Mode::BaldLld => selection.lld(operands, objects, entry, rules, dsos)?,
    }
    Ok(selection.order)
}

//! Restrict archive selection to cases where dynamic objects cannot change
//! the ordered static pulls. The client checker still owes all DSO binding,
//! as-needed, symbol-version and loader obligations.
use crate::{Error, Error::Unsupported, Input, Mode, Name, Object, Operand};
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
pub struct Member<'a> {
    pub index: usize,
    pub name: &'a [u8],
    pub thin: bool,
}

pub(super) type Owners<'a> = Vec<(usize, Option<Member<'a>>)>;

pub struct Selection<'a> {
    /// Selected regular inputs in object order, including PIE archive members.
    pub owners: Owners<'a>,
    pub objects: Vec<&'a [u8]>,
    /// Indices into the ordered argument list, retaining repeated libraries.
    pub shared: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Scope<'a> {
    unconditional: bool,
    pub(super) lld: bool,
    pub(super) names: bald_validate_provider::archive::Names<'a>,
    files: Vec<(usize, &'a [u8])>,
}

pub fn select<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<Name<'a>>) -> Result<Selection<'a>, Error> {
    select_with(mode, inputs, Some(entry.unwrap_or(b"_start")), false, None)
}

/// The caller must check that no DSO is subject to --as-needed.
pub fn select_eager<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<Name<'a>>) -> Result<Selection<'a>, Error> {
    select_with(mode, inputs, Some(entry.unwrap_or(b"_start")), true, None)
}

/// Shared links have no implicit entry demand, even if an archive can
/// supply _start. All ordinary strong references still participate.
pub fn select_shared<'a>(mode: Mode, inputs: &[Input<'a>]) -> Result<Selection<'a>, Error> {
    select_with(mode, inputs, None, false, None)
}

pub fn select_with<'a>(
    mode: Mode,
    inputs: &[Input<'a>],
    entry: Option<Name<'a>>,
    eager: bool,
    rules: Option<&'a bald_validate_paths::symbols::Rules>,
) -> Result<Selection<'a>, Error> {
    let lld = mode == Mode::BaldLld;
    let mut scope = Scope { unconditional: eager, lld, ..Scope::default() };
    let mut owners = Vec::new();
    let objects = crate::ordered(mode, inputs, entry, Some(&mut scope), Some(&mut owners), rules)?;
    Ok(Selection { objects, owners, shared: scope.files.into_iter().map(|(i, _)| i).collect() })
}

impl<'a> Scope<'a> {
    pub(super) fn record(&mut self, i: usize, input: &Input<'a>) -> Result<(), Error> {
        if input.whole_archive || !input.thin.is_empty() {
            return Err(Unsupported("unexpected archive state on shared library".into()));
        }
        let dso = bald_validate_elf::parse_pie(input.bytes).map_err(|e| Unsupported(e.to_string()))?;
        if input.native_only {
            crate::require_native(&dso)?;
        }
        self.names.record(i, &dso, input.bytes).map_err(|e| Unsupported(e.to_string()))?;
        self.files.push((i, input.bytes));
        Ok(())
    }

    pub(super) fn check_aliases(&self, objects: &[Object<'a>], selected: &[usize]) -> Result<(), Error> {
        let defs = objects
            .iter()
            .enumerate()
            .flat_map(|(i, o)| o.definitions.iter().map(move |d| (i, d.0, o.member.is_none())));
        let plain = objects.iter().flat_map(|o| o.tls.iter().map(|d| d.0));
        self.names.shared_aliases(defs, plain, selected).map_err(|why| Unsupported(why.into()))
    }

    // LLD resolves a preceding ordinary demand against the first block of
    // DSOs before considering any later lazy fallback. Leave any competing
    // earlier definition and any non-plain reference outside this proof.
    fn preceding_demands(&self, ops: &[Operand], objects: &mut [Object<'a>], entry: &[u8]) {
        let Some(&(first, _)) = self.files.first() else { return };
        let end = ops[first].objects.start;
        let mut supplied = BTreeSet::new();
        for &(pos, data) in &self.files {
            if ops[pos].objects.start != end {
                break;
            }
            supplied.extend(self.names.functions(data, entry, true));
        }
        for obj in &objects[..end] {
            for name in obj.non_plain.iter().map(|r| &r.0).chain(obj.definitions.iter().map(|d| &d.0)) {
                supplied.remove(name);
            }
        }
        for obj in &mut objects[..end] {
            obj.demands.retain(|name| !supplied.contains(name));
        }
    }

    // An unconditional DSO can satisfy plain function demands before
    // any lazy candidate. A second name may still extract that member,
    // in which case the client must check the regular winner's export.
    pub(super) fn discharge(&mut self, ops: &[Operand], objects: &mut [Object<'a>], entry: &[u8]) {
        if self.lld {
            self.preceding_demands(ops, objects, entry);
            let defs = ops.iter().enumerate().flat_map(|(pos, op)| {
                objects[op.objects.clone()].iter().flat_map(move |o| {
                    o.definitions.iter().map(move |&(n, r)| (pos, n, op.lazy && r == crate::Strength::Weak))
                })
            });
            let non_plain =
                objects.iter().flat_map(|o| o.non_plain.iter().filter_map(|&(n, demand)| demand.then_some(n)));
            let weak = self.names.weak_fallbacks(&self.files, defs, non_plain, entry);
            for obj in objects.iter_mut() {
                obj.demands.retain(|n| !weak.contains(n));
            }
        }
        let [(pos, data)] = self.files.as_slice() else { return };
        if !self.unconditional || !self.names.requirements.is_empty() || ops.iter().any(|op| op.group.is_some()) {
            return;
        }
        let mut supplied = self.names.functions(data, entry, false);
        for obj in objects.iter() {
            for (name, _) in &obj.non_plain {
                supplied.remove(name);
            }
        }
        for obj in &objects[..ops[*pos].objects.start] {
            for (name, _) in &obj.definitions {
                supplied.remove(name);
            }
        }
        for obj in objects {
            obj.demands.retain(|name| !supplied.contains(name));
        }
        self.names.defined.retain(|name| !supplied.contains(name));
    }

    pub(super) fn check(&self, ops: &[Operand], objects: &[Object<'a>], selected: &[usize]) -> Result<(), Error> {
        let &(first, _) = self.files.first().ok_or_else(|| Unsupported("no explicit shared library".into()))?;
        if self.unconditional && first == 0 {
            // Every possible provider of DSO imports is outside the
            // archives. The client still checks versions and DT_NEEDED.
            if self.names.requirements.keys().any(|n| !self.names.defined.contains(n)) {
                return Err(Unsupported("missing leading provider for DSO imports".into()));
            }
            if objects.iter().flat_map(|o| &o.definitions).any(|(name, _)| self.names.defined.contains(name)) {
                return Err(Unsupported("regular definition competes with leading provider".into()));
            }
            return Ok(());
        }
        let providers = bald_validate_provider::archive::Providers::read(&self.files);
        let chosen: BTreeSet<_> = selected.iter().copied().collect();
        let conflict = |(n, _): &(Name<'_>, bool)| {
            self.names.unqualified.contains(n) || self.names.requirements.get(n).is_some_and(|r| r.contains(&None))
        };
        let settled: BTreeSet<_> = selected[..self.names.before()].iter().copied().collect();
        let mut imports = BTreeSet::new();
        for (pos, operand) in ops.iter().enumerate() {
            for i in operand.objects.clone() {
                let obj = &objects[i];
                let chosen = chosen.contains(&i);
                if chosen && pos > first && (!obj.demands.is_empty() || obj.tls.iter().any(conflict)) {
                    if !self.lld || !operand.lazy {
                        return Err(Unsupported("nonisolated input after shared library".into()));
                    }
                    imports.extend(obj.tls.iter().filter(|x| conflict(x)).map(|x| x.0));
                }
                if !operand.lazy {
                    continue;
                }
                for &(name, _) in &obj.definitions {
                    let label = || String::from_utf8_lossy(name);
                    if chosen && self.names.defined.contains(name) && !obj.regular_winners.contains(name) {
                        return Err(Unsupported(format!(
                            "archive pull competes with a shared definition at {pos}: {:?}",
                            label()
                        )));
                    }
                    let Some(uses) = self.names.requirements.get(name) else { continue };
                    // LLD looks up the exact qualified name for foo@V.
                    if self.lld && !uses.contains(&None)
                        || settled.contains(&i)
                        || self.lld
                            && chosen
                            && pos < first
                            && obj.regular_winners.contains(name)
                            && self.names.may_pull(name)
                    {
                        continue;
                    }
                    if !providers.available(uses, name, first, pos) {
                        return Err(Unsupported(format!(
                            "DSO reference could cause an archive pull at {pos}: {:?}",
                            label()
                        )));
                    }
                }
            }
        }
        // An earlier regular winner already satisfied the late demand.
        for (ordinal, &i) in selected.iter().enumerate() {
            for (name, _) in &objects[i].definitions {
                if imports.contains(name) && self.names.precedes(name, ordinal) {
                    imports.remove(name);
                }
            }
        }
        let mut uncertain = objects.iter().enumerate().filter(|(i, _)| !self.names.independent.contains(i));
        if let Some((name, _)) = uncertain.find_map(|(_, o)| o.definitions.iter().find(|(n, _)| imports.contains(n))) {
            let name = String::from_utf8_lossy(name);
            return Err(Unsupported(format!("nonisolated archive input after shared library: {name:?}")));
        }
        Ok(())
    }
}

//! Whether an edit leaves the archive members a WebAssembly link selected
//! as they were: which, in what order, and what each name binds to.
use bald_wasm_object::object::Object;
use bald_wasm_replace_state::{Object as Record, State};
use hashbrown::{HashMap, HashSet};

/// The link's inputs, as a patch may pull from them.
pub trait Inputs<'a> {
    /// The direct input the state records under a stable name: (path, bytes).
    fn open(&self, name: &str) -> Option<(String, &'a [u8])>;
    /// The archive member that defines `symbol`, from the first archive
    /// that does: (its stable name, bytes).
    fn member(&self, symbol: &str) -> Option<(String, &'a [u8])>;
    /// Every archive member that defines `symbol`, by stable name.
    fn members(&self, symbol: &str) -> Vec<String>;
    /// Every name that several archive members define.
    fn repeated(&self) -> Vec<&str>;
    /// An input whose definitions the methods above do not see: a thin or
    /// unindexed archive, a `--start-lib` file, a library or bitcode.
    fn unsearched(&self) -> Option<&str>;
    /// Whether an archive offers `symbol` before the input (by stable name)
    /// that defines it: a new reference would load that member first.
    fn offered_before(&self, symbol: &str, definer: &str) -> bool;
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BindingStrength {
    Weak,
    Strong,
}

impl BindingStrength {
    pub fn from_weak(weak: bool) -> Self {
        if weak { Self::Weak } else { Self::Strong }
    }
}

/// The global names an object's record places, each with whether it is a
/// strong definition.
pub fn strengths(o: &Record) -> impl Iterator<Item = (&str, BindingStrength)> {
    let functions =
        o.functions.iter().filter(|f| !f.local).map(|f| (f.name.as_str(), BindingStrength::from_weak(f.weak)));
    functions.chain(o.data.iter().filter(|d| !d.local).map(|d| (d.name.as_str(), BindingStrength::from_weak(d.weak))))
}

/// The global names an object's record says it defines, placed or left
/// out (for an archive member, those left out that another input uses).
pub fn definitions(o: &Record) -> impl Iterator<Item = &str> {
    strengths(o).map(|(name, _)| name).chain(o.dead.iter().chain(&o.bound).map(String::as_str))
}

/// Which unchanged input defines each name first, and whether others do
/// too: [`REPLACED`] for a name only replaced inputs defined.
pub type Definers<'a> = HashMap<&'a str, (usize, bool)>;
pub const REPLACED: (usize, bool) = (usize::MAX, false);

pub fn definers<'a>(unchanged: &[&'a Record]) -> Definers<'a> {
    let names = unchanged.iter().map(|o| o.functions.len() + o.data.len() + o.dead.len() + o.bound.len()).sum();
    let mut definers = Definers::with_capacity(names);
    for (i, o) in unchanged.iter().enumerate() {
        for name in definitions(o) {
            definers.entry(name).and_modify(|(first, several)| *several |= *first != i).or_insert((i, false));
        }
    }
    definers
}

/// A reference to a name several inputs define may have bound to a member
/// another reference extracted: alone it would extract the first member
/// offering the name. So once the names `lost` lose references, a member
/// nothing else is sure to request must define none of those names. The
/// link's `unchanged` inputs and the `inputs` placed anew make requests.
/// Returns the unchanged members that may no longer be selected, those that
/// only others of them request included.
pub fn holds(
    unchanged: &[&Record],
    inputs: &[&Object<'_>],
    definers: &Definers<'_>,
    lost: &HashSet<&str>,
    archives: &dyn Inputs<'_>,
) -> Result<HashSet<usize>, String> {
    let member = |o: &Record| o.name.ends_with(')');
    // Dead code requests members too, by definitions left out as unused.
    let losing = |o: &Record| definitions(o).any(|name| lost.contains(name));
    if let Some(input) = archives.unsearched()
        && unchanged.iter().any(|o| losing(o))
    {
        return Err(format!("{input} may define what an input that stays selected defines"));
    }
    if !unchanged.iter().any(|o| member(o) && losing(o)) {
        return Ok(HashSet::new());
    }
    let contested = |name: &str, i: usize| {
        definers.get(name).is_some_and(|&(_, several)| several)
            || archives.members(name).iter().any(|other| *other != unchanged[i].name)
    };
    // The members a sure input requests by a name only they define.
    let mut sure: Vec<bool> = unchanged.iter().map(|o| !member(o)).collect();
    let mut work: Vec<usize> = (0..unchanged.len()).filter(|&i| sure[i]).collect();
    let request = |name: &str, sure: &mut Vec<bool>| {
        let &(i, several) = definers.get(name)?;
        (i != REPLACED.0 && !several && !sure[i] && !contested(name, i)).then(|| {
            sure[i] = true;
            i
        })
    };
    for object in inputs {
        work.extend(requested(object).filter_map(|name| request(name, &mut sure)).collect::<Vec<_>>());
    }
    while let Some(i) = work.pop() {
        let o = unchanged[i];
        work.extend(requests(o).filter_map(|name| request(name, &mut sure)).collect::<Vec<_>>());
    }
    // The others the lost references lead to may no longer be selected.
    let mut work: Vec<usize> = (0..unchanged.len()).filter(|&i| !sure[i] && losing(unchanged[i])).collect();
    let mut seen: HashSet<usize> = work.iter().copied().collect();
    while let Some(i) = work.pop() {
        if let Some((name, _)) = strengths(unchanged[i]).find(|(name, _)| contested(name, i)) {
            return Err(format!("`{name}` may come from another input than {}", unchanged[i].name));
        }
        for name in &unchanged[i].uses {
            if let Some(&(next, _)) = definers.get(name.as_str())
                && next != REPLACED.0
                && !sure[next]
                && seen.insert(next)
            {
                work.push(next);
            }
        }
    }
    Ok(seen)
}

/// The link selects a member where the inputs' order first requests it. So
/// that those whose place shows ([`State::ordered`]) keep their order, no
/// reference the edit adds or drops may lead to one, and the edit's
/// inputs, whose references may have changed order, to two.
pub fn keeps_order(state: &State, old: &[&Record], inputs: &[&Object<'_>]) -> Result<(), String> {
    if state.ordered.is_empty() {
        return Ok(());
    }
    let mut definers: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, o) in state.objects.iter().enumerate() {
        definitions(o).for_each(|name| definers.entry(name).or_default().push(i));
    }
    let selected = |o: &'_ Record| -> Vec<usize> {
        requests(o).filter_map(|name| definers.get(name)).flatten().copied().collect()
    };
    // The ordered members that references to `names` lead to.
    let leads = |names: &mut dyn Iterator<Item = &str>| {
        let mut work: Vec<usize> = names.filter_map(|name| definers.get(name)).flatten().copied().collect();
        let mut seen: HashSet<usize> = work.iter().copied().collect();
        while let Some(i) = work.pop() {
            work.extend(selected(&state.objects[i]).into_iter().filter(|&next| seen.insert(next)));
        }
        seen.into_iter().filter(|&i| state.ordered.contains(&state.objects[i].name)).count()
    };
    let before: HashSet<&str> = old.iter().flat_map(|o| requests(o)).collect();
    let after: HashSet<&str> = inputs.iter().flat_map(|o| requested(o)).collect();
    if leads(&mut before.symmetric_difference(&after).copied()) > 0 || leads(&mut before.union(&after).copied()) > 1 {
        return Err("the edit may change the order of members whose constructors or data have one".into());
    }
    Ok(())
}

/// The names `o` refers to other than weakly. Both lists are sorted.
fn requests(o: &Record) -> impl Iterator<Item = &str> {
    o.uses.iter().filter(|name| o.weak_uses.binary_search(name).is_err()).map(String::as_str)
}

/// The names `o` refers to other than weakly.
fn requested<'o>(o: &'o Object<'_>) -> impl Iterator<Item = &'o str> {
    let strong = o.symbols.iter().filter(|s| s.undefined() && !s.weak() && !s.local() && s.kind <= 1);
    strong.map(|s| s.name).filter(|name| !name.is_empty())
}

/// Where several inputs define a name, what the link had loaded when it
/// was first requested says which of them it takes. An edit that adds or
/// drops a request moves the loading of the members it leads to, unless an
/// `unchanged` object requests them before any archive offers them: none
/// of those moved may request such a name.
pub fn keeps_first(
    old: &[&Record],
    unchanged: &[&Record],
    inputs: &[&Object<'_>],
    definers: &Definers<'_>,
    archives: &dyn Inputs<'_>,
) -> Result<(), String> {
    let member = |o: &Record| o.name.ends_with(')');
    let mut moved: HashSet<&str> = HashSet::new();
    let mut after: HashMap<_, HashSet<&str>> =
        inputs.iter().map(|o| (bald_input_name::stable_input_name(&o.name), requested(o).collect())).collect();
    for o in old {
        let mut now = after.remove(o.name.as_str()).unwrap_or_default();
        moved.extend(requests(o).filter(|name| !now.remove(name)));
        moved.extend(now);
    }
    moved.extend(after.into_values().flatten());
    // A name one object defines is that object's however it is reached.
    moved.retain(|name| {
        definers.get(name).is_some_and(|&(i, several)| several || (i != REPLACED.0 && member(unchanged[i])))
    });
    if moved.is_empty() {
        return Ok(());
    }
    if let Some(input) = archives.unsearched() {
        return Err(format!("{input} may define what the edit requests"));
    }
    // Objects are all loaded, in any order: an archive has to offer it.
    let several = definers.iter().filter(|(_, (_, several))| *several).map(|(name, _)| *name);
    let mut names: Vec<&str> = several.filter(|name| archives.member(name).is_some()).collect();
    names.extend(archives.repeated().into_iter().filter(|name| {
        let definer = definers.get(name).filter(|&&(i, _)| i != REPLACED.0 && member(unchanged[i]));
        definer.is_some_and(|&(i, _)| archives.offered_before(name, &unchanged[i].name))
    }));
    // From those names, of which a link has few, back to the requests
    // that lead to them.
    let mut asked = Asked { unchanged, reads: 0, direct: None };
    let mut fixed = |name: &str| asked.directly(name).is_some_and(|o| !archives.offered_before(name, &o.name));
    let mut leading: HashSet<&str> = names.into_iter().filter(|name| !fixed(name)).collect();
    let mut members: Vec<&&Record> = unchanged.iter().filter(|o| member(o)).collect();
    let mut opens = |o: &Record| !definitions(o).any(&mut fixed);
    for _ in 0..PASSES {
        if let Some(name) = leading.iter().find(|name| moved.contains(*name)) {
            return Err(may_change(name));
        }
        let before = leading.len();
        members.retain(|o| {
            let leads =
                o.uses.iter().any(|name| leading.contains(name.as_str()) && o.weak_uses.binary_search(name).is_err());
            if leads && opens(o) {
                leading.extend(definitions(o));
            }
            !leads
        });
        if leading.len() == before {
            return Ok(());
        }
    }
    // A chain of members takes a pass for each: look up who requests a name.
    let mut askers: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, o) in members.iter().enumerate() {
        requests(o).for_each(|name| askers.entry(name).or_default().push(i));
    }
    let mut work: Vec<&str> = leading.iter().copied().collect();
    while let Some(name) = work.pop() {
        if moved.contains(name) {
            return Err(may_change(name));
        }
        // A member met again adds no name.
        for i in askers.remove(name).into_iter().flatten().filter(|&i| opens(members[i])) {
            work.extend(definitions(members[i]).filter(|name| leading.insert(name)));
        }
    }
    Ok(())
}

/// The passes over a link's members before an index of their requests repays itself.
const PASSES: usize = 4;

fn may_change(name: &str) -> String {
    format!("the edit's use of `{name}` may change which definitions the link takes")
}

/// Which input other than an archive's member first requests a name.
struct Asked<'a> {
    unchanged: &'a [&'a Record],
    /// The names looked for in every input so far: an index repays itself after some.
    reads: usize,
    direct: Option<HashMap<&'a str, &'a Record>>,
}

impl<'a> Asked<'a> {
    fn directly(&mut self, name: &str) -> Option<&'a Record> {
        let mut direct = self.unchanged.iter().copied().filter(|o| !o.name.ends_with(')'));
        self.reads += 1;
        if self.reads <= 16 {
            let among = |names: &[String]| names.binary_search_by(|n| n.as_str().cmp(name)).is_ok();
            return direct.find(|o| among(&o.uses) && !among(&o.weak_uses));
        }
        let index = self.direct.get_or_insert_with(|| {
            let mut index = HashMap::new();
            direct.for_each(|o| requests(o).for_each(|name| _ = index.entry(name).or_insert(o)));
            index
        });
        index.get(name).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Archives(Vec<String>);

    impl Inputs<'static> for Archives {
        fn open(&self, _: &str) -> Option<(String, &'static [u8])> {
            None
        }
        fn member(&self, _: &str) -> Option<(String, &'static [u8])> {
            None
        }
        fn members(&self, _: &str) -> Vec<String> {
            Vec::new()
        }
        fn repeated(&self) -> Vec<&str> {
            self.0.iter().map(String::as_str).collect()
        }
        fn unsearched(&self) -> Option<&str> {
            None
        }
        fn offered_before(&self, _: &str, _: &str) -> bool {
            true
        }
    }

    fn record(name: String, defines: String, uses: String) -> Record {
        Record { name, bound: vec![defines], uses: vec![uses], ..Record::default() }
    }

    /// Whether an edit that stops requesting `f0` keeps what the link takes, where member `i` of `count` defines
    /// `f{i}` and requests the next one's, and several members offer the last one's and `others`.
    fn keeps(count: usize, broken: Option<usize>, others: usize) -> bool {
        let link = |i: usize| if broken == Some(i) { "none".into() } else { format!("f{}", i + 1) };
        let mut records: Vec<_> =
            (0..count).map(|i| record(format!("l.a(m{i}.o)"), format!("f{i}"), link(i))).collect();
        records.extend((0..others).map(|i| record(format!("l.a(x{i}.o)"), format!("x{i}"), "none".into())));
        let unchanged: Vec<&Record> = records.iter().collect();
        let mut repeated: Vec<_> = (0..others).map(|i| format!("x{i}")).collect();
        repeated.push(format!("f{}", count - 1));
        let old = record("a.o".into(), "a".into(), "f0".into());
        keeps_first(&[&old], &unchanged, &[], &definers(&unchanged), &Archives(repeated)).is_ok()
    }

    #[test]
    fn a_long_chain_of_members_leads_back_to_the_edit() {
        for count in [1, 2, PASSES, PASSES + 1, 40] {
            for others in [0, 40] {
                assert!(!keeps(count, None, others), "{count} {others}");
                for broken in 0..count - 1 {
                    assert!(keeps(count, Some(broken), others), "{count} {broken} {others}");
                }
            }
        }
    }

    #[test]
    fn a_direct_request_fixes_a_name_however_many_are_looked_for() {
        let member = |i: usize| record(format!("l.a(m{i}.o)"), format!("f{i}"), "none".into());
        let mut records: Vec<_> = (0..40).map(member).collect();
        records.push(record("b.o".into(), "b".into(), "f39".into()));
        records.push(Record { weak_uses: vec!["f7".into()], ..record("c.o".into(), "c".into(), "f7".into()) });
        let unchanged: Vec<&Record> = records.iter().collect();
        let mut asked = Asked { unchanged: &unchanged, reads: 0, direct: None };
        for _ in 0..2 {
            for i in 0..40 {
                let by = asked.directly(&format!("f{i}")).map(|o| o.name.as_str());
                assert_eq!(by, (i == 39).then_some("b.o"));
            }
        }
    }
}

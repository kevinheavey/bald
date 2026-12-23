//! Replay only enabled LLD trace events from selected inputs and lazy catalogs.
use bald_input_types::LazySym;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use rustc_hash::FxHashMap;

/// A global's file, name, whether it defines (and as a common), and
/// whether a reference to it is strong.
pub(super) type Occurrence<'link> = (&'link str, &'link [u8], bool, bool, bool, u64);

pub(super) fn symbol<'link, T: ExtractionInput<'link>>(unit: &T, at: usize) -> Option<Occurrence<'link>> {
    match unit.extraction_view() {
        ExtractionView::Object(object) => {
            let symbol = object.symbols.get(object.first_global + at)?;
            let defined = symbol.st_shndx != bald_elf_types::SHN_UNDEF;
            let common = symbol.st_shndx == bald_elf_types::SHN_COMMON;
            let strong = symbol.binding() != bald_elf_types::STB_WEAK;
            Some((object.name, object.sym_name(symbol), defined, common, strong, symbol.st_size))
        }
        ExtractionView::Summary { name, syms, .. } => {
            let (symbol, defined, common, strong) = match syms.get(at)? {
                LazySym::Def(name) | LazySym::StrongDef(name) => (*name, true, false, true),
                LazySym::Common(name) => (*name, true, true, true),
                LazySym::StrongUndef(name) => (*name, false, false, true),
                LazySym::WeakUndef(name) => (*name, false, false, false),
            };
            Some((name, symbol, defined, common, strong, 0))
        }
        ExtractionView::Dso(_) => None,
    }
}

/// Archive members waiting for a reference to a name, by the name's number.
struct Waiting {
    /// The first member to define it. Nearly every name has one alone.
    first: Vec<u32>,
    others: FxHashMap<usize, Vec<u32>>,
}

impl Waiting {
    const NOBODY: u32 = u32::MAX;

    fn push(&mut self, name: usize, member: usize) {
        if self.first[name] == Self::NOBODY {
            self.first[name] = member as u32;
        } else {
            self.others.entry(name).or_default().push(member as u32);
        }
    }

    /// The first member that is not in the link yet.
    fn find(&self, name: usize, emitted: &[bool]) -> Option<usize> {
        let first = self.first[name];
        if first == Self::NOBODY {
            return None;
        }
        let others = || self.others.get(&name).into_iter().flatten();
        std::iter::once(&first).chain(others()).map(|&member| member as usize).find(|&member| !emitted[member])
    }
}

pub(super) fn visit<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    units: &[T],
    live: &[bool],
    requested: &[String],
    roots: &bald_resolve_extract_types::Roots<'_>,
    ir: Option<&[bool]>,
    mut output: impl FnMut(std::fmt::Arguments<'_>),
) {
    let mut numbers: FxHashMap<&[u8], usize> = FxHashMap::default();
    let mut traced: Vec<&[u8]> = Vec::new();
    for name in requested {
        numbers.entry(name.as_bytes()).or_insert_with(|| {
            traced.push(name.as_bytes());
            traced.len() - 1
        });
    }
    let first: Vec<&[u8]> = roots.undefined.iter().chain(roots.forced).map(|name| name.as_bytes()).collect();
    let plan = crate::plan::new(par, units, live, &traced, &first);
    let is_traced = |name: usize| name < traced.len();
    let mut defined = vec![false; plan.names];
    let mut demanded = vec![false; plan.names];
    for name in plan.roots {
        demanded[name] = true;
    }
    let mut waiting = Waiting { first: vec![Waiting::NOBODY; plan.names], others: FxHashMap::default() };
    let mut emitted = vec![false; units.len()];
    let mut lazy = vec![false; traced.len()];
    let mut ir_defined = vec![false; traced.len()];
    let mut stack = Vec::new();
    // Traced commons still common, with the file that holds them.
    let mut commons: Vec<Option<(&str, u64)>> = vec![None; traced.len()];
    for (index, unit) in units.iter().enumerate() {
        if emitted[index] {
            continue;
        }
        let events = &plan.events[index];
        match unit.extraction_view() {
            ExtractionView::Summary { name: file, lazy: true, .. } => {
                // lld adds a member's definitions in symbol order and extracts it at the first
                // one already demanded: the definitions before that one are still traced lazy.
                let definitions = || events.from(0).filter(|event| event.defines);
                let immediate = definitions()
                    .find(|event| live[index] && demanded[event.name] && !defined[event.name])
                    .map(|event| event.at);
                for event in definitions().take_while(|event| immediate.is_none_or(|at| event.at < at)) {
                    if is_traced(event.name) && !defined[event.name] {
                        lazy[event.name] = true;
                        let name = String::from_utf8_lossy(traced[event.name]);
                        output(format_args!("{file}: lazy definition of {name}"));
                    }
                    if live[index] && immediate.is_none() {
                        waiting.push(event.name, index);
                    }
                }
                if immediate.is_none() {
                    continue;
                }
            }
            ExtractionView::Dso(dso) => {
                // lld traces each dynamic symbol as it reads it: the
                // undefined ones, which a hashed table lists first, then the
                // definitions, except those a common already holds.
                for reference in &dso.refs {
                    if !matches!(reference.kind, bald_dynamic::DsoRefKind::Needed)
                        && numbers.contains_key(reference.name)
                    {
                        output(format_args!("{}: reference to {}", dso.name, String::from_utf8_lossy(reference.name)));
                    }
                }
                let mut matches: Vec<_> = (traced.iter().enumerate())
                    .filter(|&(number, _)| commons[number].is_none())
                    .filter_map(|(_, &name)| Some((dso.definition(name)?, name)))
                    .collect();
                matches.sort_unstable_by_key(|(symbol, name)| (**symbol as *const _ as usize, *name));
                for (_, name) in matches {
                    output(format_args!("{}: shared definition of {}", dso.name, String::from_utf8_lossy(name)));
                }
                events.from(0).for_each(|event| defined[event.name] = true);
                continue;
            }
            ExtractionView::Object(_) | ExtractionView::Summary { .. } if !live[index] => continue,
            ExtractionView::Object(_) | ExtractionView::Summary { .. } => {}
        }
        emitted[index] = true;
        stack.push((index, 0));
        while let Some((current, at)) = stack.last_mut() {
            let Some(event) = plan.events[*current].next(*at) else {
                stack.pop();
                continue;
            };
            *at = event.at + 1;
            let number = event.name;
            let mut strong = true;
            if is_traced(number)
                && let Some((file, name, definition, common, is_strong, size)) = symbol(&units[*current], event.at)
            {
                strong = is_strong;
                let what = match (definition, common) {
                    (true, true) => "common definition of",
                    (true, false) => "definition of",
                    (false, _) => "reference to",
                };
                if !common || !defined[number] {
                    output(format_args!("{file}: {what} {}", String::from_utf8_lossy(name)));
                }
                if common {
                    if let Some(winner) = &mut commons[number] {
                        if size > winner.1 {
                            *winner = (file, size);
                        }
                    } else if !defined[number] {
                        commons[number] = Some((file, size));
                    }
                } else if definition {
                    commons[number] = None;
                }
                ir_defined[number] |= definition && ir.is_some_and(|flags| flags[*current]);
            }
            if event.defines {
                defined[number] = true;
            } else if strong && !defined[number] {
                demanded[number] = true;
                if let Some(next) = waiting.find(number, &emitted) {
                    emitted[next] = true;
                    stack.push((next, 0));
                }
            }
        }
    }
    // lld then turns the remaining commons into definitions, even under -r,
    // and says so.
    for name in requested {
        if let Some((file, _)) = commons[numbers[name.as_bytes()]] {
            output(format_args!("{file}: definition of {name}"));
        }
    }
    for name in requested {
        let number = numbers[name.as_bytes()];
        if std::mem::take(&mut ir_defined[number]) || (std::mem::take(&mut lazy[number]) && !defined[number]) {
            output(format_args!("<internal>: reference to {name}"));
        }
    }
}

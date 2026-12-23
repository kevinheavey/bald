use bald_input_types::{LazyRows, LazySym};
use bald_resolve_extract_expressions::expand;
use bald_resolve_extract_types::expressions::{Plan, Provide, Read};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};

/// An archive member that defines the first name and refers to the second.
struct Member {
    names: [&'static [u8]; 2],
    syms: [LazySym<'static>; 2],
}
impl<'link> ExtractionInput<'link> for &'link Member {
    fn extraction_view(&self) -> ExtractionView<'_, 'link> {
        ExtractionView::Summary {
            name: "lib.a(member.o)",
            data: &[],
            syms: LazyRows::Ready(&self.syms),
            meta: &[],
            lazy: true,
        }
    }
}

const NAMES: [&str; 7] = ["a", "b", "c", "d", "e", "f", "g"];

fn read(name: &str) -> Read {
    Read { guard: None, name: name.into(), position: 1, scan_position: 1 }
}

fn plan(reads: &[usize], provides: &[(usize, Vec<usize>)]) -> Plan {
    let names = |reads: &[usize]| reads.iter().map(|&name| read(NAMES[name])).collect();
    Plan {
        lld: true,
        reads: names(reads),
        provides: provides
            .iter()
            .map(|(name, reads)| Provide {
                position: 1,
                name: NAMES[*name].into(),
                reads: names(reads),
                unconditional: false,
            })
            .collect(),
        ..Default::default()
    }
}

/// Members that `reads` reach, through references too.
fn select(members: &[Member], plan: &Plan) -> Vec<bool> {
    let mut live = vec![false; members.len()];
    let mut names: Vec<&[u8]> = plan.reads.iter().map(|read| read.name.as_bytes()).collect();
    while let Some(name) = names.pop() {
        for (member, live) in members.iter().zip(&mut live) {
            if !*live && member.names[0] == name {
                *live = true;
                names.push(member.names[1]);
            }
        }
    }
    live
}

/// One selection for each level of providers.
fn by_levels(members: &[Member], plan: &Plan) -> Vec<Read> {
    let mut reads = plan.reads.clone();
    loop {
        let live = select(members, &Plan { reads: reads.clone(), ..Default::default() });
        let named =
            |at: usize, name: &[u8]| members.iter().zip(&live).any(|(member, live)| *live && member.names[at] == name);
        let before = reads.clone();
        for provide in plan.provides.iter().rev() {
            let name = provide.name.as_bytes();
            let lazy = members.iter().any(|member| member.names[0] == name);
            if (lazy || named(1, name) || before.iter().any(|read| read.name.as_bytes() == name)) && !named(0, name) {
                for read in &provide.reads {
                    if !reads.contains(read) {
                        reads.push(read.clone());
                    }
                }
            }
        }
        if reads == before {
            return reads;
        }
    }
}

#[test]
fn chains_open_in_the_order_of_one_selection_for_each_level() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    for _ in 0..20_000 {
        let provides: Vec<_> =
            (0..1 + random(6)).map(|_| (random(7), (0..random(3)).map(|_| random(7)).collect())).collect();
        let plan = plan(&[random(7)], &provides);
        let members: Vec<_> = (0..random(3))
            .map(|_| {
                let names = [random(7), random(7)].map(|name| NAMES[name].as_bytes());
                Member { names, syms: [LazySym::StrongDef(names[0]), LazySym::StrongUndef(names[1])] }
            })
            .collect();
        let inputs: Vec<_> = members.iter().collect();
        let expanded = expand(&inputs, &[], &plan, |plan| Ok(select(&members, plan))).unwrap();
        let expected = by_levels(&members, &plan);
        let names = |reads: &[Read]| reads.iter().map(|read| read.name.to_string()).collect::<Vec<_>>();
        assert_eq!(names(&expanded.reads), names(&expected), "{provides:?}");
    }
}

#[test]
fn a_long_chain_takes_few_selections() {
    let provides = (0..50_000)
        .map(|index| Provide {
            position: 1,
            name: format!("s{}", index + 1).into(),
            reads: vec![read(&format!("s{index}"))],
            unconditional: false,
        })
        .collect();
    let plan = Plan { lld: true, reads: vec![read("s50000")], provides, ..Default::default() };
    let mut selections = 0;
    let expanded = expand(&[] as &[&Member], &[], &plan, |_| {
        selections += 1;
        Ok(Vec::new())
    });
    assert_eq!(expanded.unwrap().reads.len(), 50_001);
    assert_eq!(selections, 2);
}

/// Elect a replacement only where the old owner is absent. A live
/// incumbent still goes through the normal promotion and collision checks.
pub fn elect<'a: 'o, 'o>(
    objects: impl Iterator<Item = &'o Object<'a>>,
    defines: &[FxHashSet<&'o [u8]>],
    owner: &mut FxHashMap<&'o [u8], ObjectIndex>,
    order: &dyn Fn(ObjectIndex) -> Option<LinkOrder>,
) -> Result<(), String> {
    let mut choices = FxHashMap::default();
    for (k, object) in objects.enumerate() {
        for (i, s) in object.symbols.iter().enumerate() {
            if !s.in_section() || s.binding() == bald_elf_types::STB_LOCAL {
                continue;
            }
            let name = object.symbol_name(i);
            if !defines[k].contains(name) || owner.get(name).is_some_and(|&o| defines[o.0].contains(name)) {
                continue;
            }
            let here = ObjectIndex(k);
            let candidate =
                if s.binding() == bald_elf_types::STB_WEAK { Candidate::Weak(here) } else { Candidate::Strong(here) };
            let prior = choices.entry(name).or_insert(candidate);
            if prior.object() == here {
                continue;
            }
            match (candidate, *prior) {
                (Candidate::Weak(a), Candidate::Weak(b)) => {
                    let (a, b) = order(a).zip(order(b)).ok_or("unknown order of competing weak copies")?;
                    if a < b {
                        *prior = candidate;
                    }
                }
                (Candidate::Strong(_), _) => *prior = candidate,
                (Candidate::Weak(_), Candidate::Strong(_)) => {}
            }
        }
    }
    owner.extend(choices.into_iter().map(|(name, c)| (name, c.object())));
    Ok(())
}

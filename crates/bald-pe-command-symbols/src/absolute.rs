use bald_script_expr::Expr;
use bald_script_sections::Sections;
use rustc_hash::FxHashMap;

/// Avoid an additional values allocation for ordinary 32-bit COFF absolutes.
pub fn wide_values(values: &[(String, u64)]) -> Vec<u64> {
    if values.iter().any(|(_, value)| *value > u64::from(u32::MAX)) {
        values.iter().map(|(_, value)| *value).collect()
    } else {
        Vec::new()
    }
}

/// Repeated `--defsym` arguments, which parse as an ordered assignment
/// program, as GNU ld assigns them: the last assignment to a name wins, a
/// numeric one as an absolute value and a bare symbol as an alias of it.
/// Other expressions need a linker-script environment and continue through
/// the frontend's existing unsupported-script diagnostic.
#[derive(Debug, Default, PartialEq)]
pub struct Assignments {
    pub values: Vec<(String, u64)>,
    pub aliases: Vec<(String, String)>,
}

pub fn command_line_assignments(sections: &Sections) -> Option<Assignments> {
    let mut last: Vec<(String, Result<u64, String>)> = Vec::new();
    let mut positions: FxHashMap<&[u8], usize> = FxHashMap::default();
    for assign in sections.only_assignments()? {
        if assign.provide || assign.hidden {
            return None;
        }
        let folded = bald_script_fold::fold_constants_for(assign.expr.clone(), false).ok()?;
        let value = if let Expr::Num(value) = folded {
            Ok(value)
        } else if let Expr::Sym(target) = folded {
            Err(target.to_string())
        } else {
            return None;
        };
        let name = assign.name.as_bytes();
        if let Some(&index) = positions.get(name) {
            last[index].1 = value;
        } else {
            positions.insert(name, last.len());
            last.push((assign.name.to_string(), value));
        }
    }
    let mut assignments = Assignments::default();
    for (name, value) in last {
        match value {
            Ok(value) => assignments.values.push((name, value)),
            Err(target) => assignments.aliases.push((name, target)),
        }
    }
    Some(assignments)
}

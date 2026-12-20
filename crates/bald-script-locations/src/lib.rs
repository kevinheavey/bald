//! Location symbols (GNU ld PR 32867).
//!
//! GNU ld reads every absolute symbol as a plain number inside an output
//! section, so `END = .;` between sections, read in a later section, gets
//! that section's start added a second time. Bald instead reads such a
//! *location symbol* there as the address it is.
//!
//! A location symbol's effective definition is outside every output section
//! and its value derives from a location: `.`, `ALIGN(.)`/`ALIGN(n)`, `ADDR`,
//! `LOADADDR`, `ORIGIN`, `SEGMENT_START`, `DATA_SEGMENT_*` or another location
//! symbol, combined with numbers through `+`/`-`, `MAX`/`MIN`, `ALIGN(x, n)`
//! or a conditional whose branches are both locations. A difference of two
//! locations is a number, including a location defined within a section.
//! Symbols from literals (`SIZE = 1024;`), input
//! objects and `--defsym` keep GNU ld's reading.

use bald_script_expr::{Assign, Expr};
use bald_script_name::Name;
use bald_script_operators::BinOp;
use bald_script_sections::{Command, Sections};
use rustc_hash::{FxHashMap, FxHashSet};

/// Is `name` a location symbol of `script`? Classified once per script.
#[inline]
pub fn is_location(script: &Sections, name: &[u8]) -> bool {
    script.location_symbols.get_or_init(|| locations(script))[0].contains(name)
}

/// Does GNU ld read `name`, a symbol bound to a section by `.`, as that
/// section's? Not one assigned only between sections: GNU ld keeps those
/// absolute while it evaluates the script, forward reads included.
#[inline]
pub fn gnu_sectioned(script: &Sections, name: &[u8]) -> bool {
    !script.lld && !script.location_symbols.get_or_init(|| locations(script))[1].contains(name)
}

fn locations(script: &Sections) -> [FxHashSet<Name>; 2] {
    let mut last = FxHashMap::default();
    for assign in script.effective_assignments().filter(|a| !a.is_dot()) {
        last.insert(assign.name.as_bytes(), assign);
    }
    let outside: FxHashSet<*const Assign> = script
        .commands()
        .iter()
        .filter_map(|command| match command {
            Command::Assign(assign) => Some(std::ptr::from_ref(assign)),
            Command::Output(_) | Command::Discard(_) | Command::Assert(..) => None,
        })
        .collect();
    // A name also assigned inside a section may be read with that value,
    // a number to GNU ld, before its last (location) assignment runs.
    let inside: FxHashSet<&[u8]> = script
        .effective_assignments()
        .filter(|a| !a.is_dot() && !outside.contains(&std::ptr::from_ref(a)))
        .map(|a| a.name.as_bytes())
        .collect();
    // A definition inside a section never needs the location-symbol
    // exception itself. It can still supply an address to a difference
    // outside it, e.g. Linux's `text_size = _etext - _stext`.
    let mut classes = Classes { last: &last, known: FxHashMap::default() };
    let mut locations = FxHashSet::default();
    let mut between = FxHashSet::default();
    for &name in last.keys().filter(|name| !inside.contains(*name)) {
        if classes.symbol(name) {
            locations.insert(Name::from(name));
        }
        between.insert(Name::from(name));
    }
    [locations, between]
}

struct Classes<'a> {
    /// Each name's last effective assignment, including section bodies.
    last: &'a FxHashMap<&'a [u8], &'a Assign>,
    /// `None` while a name is being classified: a cycle is no location.
    known: FxHashMap<&'a [u8], Option<bool>>,
}

impl<'a> Classes<'a> {
    fn symbol(&mut self, name: &'a [u8]) -> bool {
        if let Some(known) = self.known.get(name) {
            return known.unwrap_or(false);
        }
        let Some(&assign) = self.last.get(name) else { return false };
        self.known.insert(name, None);
        let location = self.location(&assign.expr);
        self.known.insert(name, Some(location));
        location
    }
    #[expect(clippy::wildcard_enum_match_arm)]
    fn location(&mut self, e: &'a Expr) -> bool {
        match e {
            Expr::Dot
            | Expr::Align(None, _)
            | Expr::Addr(_)
            | Expr::LoadAddr(_)
            | Expr::Origin(_)
            | Expr::SegmentStart(..)
            | Expr::DataSegmentAlign(..)
            | Expr::DataSegmentRelroEnd(..)
            | Expr::DataSegmentEnd(_) => true,
            Expr::Sym(name) => self.symbol(name.as_bytes()),
            Expr::Bin(op, a, b) => {
                let l = self.location(a);
                self.combine(l, *op, b)
            }
            Expr::Chain(first, rest) => {
                let mut l = self.location(first);
                for (op, b) in rest {
                    l = self.combine(l, *op, b);
                }
                l
            }
            Expr::Align(Some(a), _) => self.location(a),
            Expr::Max(a, b) | Expr::Min(a, b) => {
                let l = self.location(a);
                self.location(b) || l
            }
            Expr::Cond(_, a, b) => self.location(a) && self.location(b),
            _ => false,
        }
    }
    /// A location plus or minus a number stays a location; a difference of
    /// two locations, and every other operator, gives a number.
    #[expect(clippy::wildcard_enum_match_arm)]
    fn combine(&mut self, l: bool, op: BinOp, r: &'a Expr) -> bool {
        match op {
            BinOp::Add => l != self.location(r),
            BinOp::Sub => l && !self.location(r),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::is_location;

    #[test]
    fn classifies_symbols() {
        let source = "LIT = 1024;\nSHIFT = 1 << 20;\nSECTIONS {\n .a 0x1000 : { *(.a) INSIDE = .; }\n \
                      END = .;\n SIZE = END - INSIDE;\n ALIAS = INSIDE + 4;\n \
                      PLUS = END + LIT;\n BACK = END - 4;\n LEN = END - START;\n START = ADDR(.a);\n \
                      FROM = LIT - END;\n BIG = MAX(END, 0x2000);\n UP = ALIGN(END, 16);\n PAGE = ALIGN(16);\n \
                      PICK = DEFINED(x) ? END : PLUS;\n MIXED = DEFINED(x) ? END : 4;\n TWICE = END * 2;\n \
                      LATE = .;\n .b : { LATE = 4; }\n LMA = LOADADDR(.a);\n}\n";
        let script = bald_script_parse::parse(source).unwrap().sections.unwrap();
        for name in ["END", "ALIAS", "PLUS", "BACK", "START", "BIG", "UP", "PAGE", "PICK", "LMA"] {
            assert!(is_location(&script, name.as_bytes()), "{name} is a location");
        }
        for name in ["LIT", "SIZE", "SHIFT", "INSIDE", "LEN", "FROM", "MIXED", "TWICE", "LATE", "missing"] {
            assert!(!is_location(&script, name.as_bytes()), "{name} is not a location");
        }
    }
}

//! Check ELF constructor/destructor priorities, archive extraction, partial
//! links, and section GC against the observed order of a generated program.
use anyhow::{Result, bail};
use bald_test_support_fuzz::{Case, Rng, checked, finding, semantic};
use serde_json::json;
use std::fmt::Write as _;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Constructor,
    Destructor,
}

struct Entry {
    kind: Kind,
    name: String,
    written: Option<u16>,
}

impl Entry {
    // GCC emits explicit priority 65535 into the ordinary .init_array or
    // .fini_array. It therefore ties with an omitted priority.
    fn priority(&self) -> u16 {
        self.written.unwrap_or(u16::MAX)
    }

    fn declaration(&self) -> String {
        let attribute = match self.kind {
            Kind::Constructor => "constructor",
            Kind::Destructor => "destructor",
        };
        let arg = self.written.map(|p| format!("({p})")).unwrap_or_default();
        let name = &self.name;
        format!("__attribute__(({attribute}{arg})) static void {name}(void) {{ puts(\"{name}\"); fflush(stdout); }}\n")
    }
}

struct Plan {
    units: Vec<Vec<Entry>>,
    order: Vec<usize>,
    archived: Option<usize>,
    touched: Vec<usize>,
    whole_archive: bool,
    staged: bool,
    gc: bool,
}

impl Plan {
    fn generate(rng: &mut Rng) -> Self {
        let count = rng.int(2, 4);
        let mut units = Vec::new();
        for unit in 0..count {
            let mut entries = Vec::new();
            for slot in 0..rng.int(1, 3) {
                let written = rng.choice(&[None, None, Some(101), Some(150), Some(200), Some(500), Some(65535)]);
                entries.push(Entry { kind: Kind::Constructor, name: format!("u{unit}_ctor{slot}"), written });
                if !rng.chance(0.4) {
                    entries.push(Entry { kind: Kind::Destructor, name: format!("u{unit}_dtor{slot}"), written });
                }
            }
            units.push(entries);
        }
        let archived = (count > 2 && rng.chance(0.5)).then(|| rng.below(count));
        let whole_archive = archived.is_some() && rng.chance(0.5);
        let touched = (0..count).filter(|_| rng.chance(0.5)).collect();
        let staged = rng.chance(0.3);
        let gc = rng.chance(0.3);
        let mut order: Vec<_> = (0..count).collect();
        rng.shuffle(&mut order);
        Self { units, order, archived, touched, whole_archive, staged, gc }
    }

    fn live(&self, unit: usize) -> bool {
        self.archived != Some(unit) || self.whole_archive || self.touched.contains(&unit)
    }

    fn expected(&self) -> Vec<&str> {
        // Stable sorting preserves the link order and source order on ties.
        let mut entries: Vec<_> =
            self.order.iter().copied().filter(|&i| self.live(i)).flat_map(|i| &self.units[i]).collect();
        entries.sort_by_key(|entry| entry.priority());
        let names = |kind| entries.iter().filter(move |entry| entry.kind == kind).map(|entry| entry.name.as_str());
        names(Kind::Constructor).chain(["main"]).chain(names(Kind::Destructor).rev()).collect()
    }

    fn write(&self, c: &Case) -> Result<()> {
        for (index, entries) in self.units.iter().enumerate() {
            let mut source = String::from("#include <stdio.h>\n");
            for entry in entries {
                source.push_str(&entry.declaration());
            }
            writeln!(source, "int unit{index}_touch(void) {{ return {index}; }}")?;
            c.write(format!("u{index}.c"), source)?;
        }
        let mut main = String::from("#include <stdio.h>\n");
        for i in &self.touched {
            writeln!(main, "int unit{i}_touch(void);")?;
        }
        main.push_str("int main(void) {\n  int sum = 0;\n");
        for i in &self.touched {
            writeln!(main, "  sum += unit{i}_touch();")?;
        }
        main.push_str("  puts(\"main\");\n  fflush(stdout);\n  return sum >= 0 ? 0 : 1;\n}\n");
        c.write("main.c", main)?;
        let live = (0..self.units.len()).filter(|&i| self.live(i)).collect::<Vec<_>>();
        let entries = || self.units.iter().flatten();
        let shape = json!({
            "order": self.order, "archived": self.archived.as_slice(),
            "whole_archive": self.whole_archive, "touched": self.touched,
            "staged": self.staged, "gc": self.gc, "live": live, "expected": self.expected(),
            "arch": c.target.name, "mode": c.mode,
            "coverage": {
                (format!("arch_{}", c.target.name)): true,
                (format!("mode_{}", c.mode)): true,
                "archive": self.archived.is_some(), "whole_archive": self.whole_archive,
                "unreferenced_archive_member": live.len() < self.units.len(),
                "staged": self.staged, "gc": self.gc,
                "prioritized": entries().any(|e| e.priority() < u16::MAX),
                "plain": entries().any(|e| e.priority() == u16::MAX),
                "default_priority_spelled": entries().any(|e| e.written == Some(u16::MAX))
            }
        });
        c.write("shape.json", serde_json::to_vec_pretty(&shape)?)
    }

    fn check(&self, c: &Case, candidate: bool) -> Result<()> {
        let name = if candidate { "bald" } else { "reference" };
        let driver = c.driver(candidate)?;
        let base = || {
            let mut cmd = c.cmd(c.target.cc());
            cmd.args(&driver).args(["-O1", "-Werror=attributes"]);
            cmd
        };
        let mut inputs = Vec::new();
        for &i in &self.order {
            let source = format!("u{i}.c");
            if self.archived == Some(i) {
                let member = format!("{name}-u{i}.o");
                checked(base().args(["-c", "-o", &member, &source]), 60, candidate)?;
                let archive = format!("lib{name}u{i}.a");
                checked(c.cmd(c.target.ar()).args(["rcs", &archive, &member]), 60, false)?;
                if self.whole_archive {
                    inputs.extend(["-Wl,--whole-archive".into(), archive, "-Wl,--no-whole-archive".into()]);
                } else {
                    inputs.push(archive);
                }
            } else if self.staged {
                let stage = format!("{name}-stage{i}.o");
                checked(base().args(["-r", "-nostdlib", "-o", &stage, &source]), 60, candidate)?;
                inputs.push(stage);
            } else {
                inputs.push(source);
            }
        }
        let output = format!("{name}.out");
        let mut link = base();
        link.args(["-o", &output, "main.c"]).args(inputs);
        if self.gc {
            link.args(["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"]);
        }
        checked(&mut link, 60, candidate)?;
        let result = checked(&mut c.program(&output), 60, candidate)?;
        let text = String::from_utf8_lossy(&result.stdout);
        let expected = self.expected();
        if !text.split_whitespace().eq(expected.iter().copied()) {
            let message =
                format!("{output} ran initializers in the wrong order\nexpected {}\nactual {text}", expected.join(" "));
            if candidate {
                return Err(finding(message));
            }
            bail!(message);
        }
        Ok(())
    }
}

fn main() {
    semantic("init-order", &["gcc", "ar"], |case, rng| {
        let plan = Plan::generate(rng);
        plan.write(case)?;
        plan.check(case, false)?;
        plan.check(case, true)
    });
}

#[cfg(test)]
mod tests {
    use super::{Entry, Kind, Plan};
    use bald_test_support_fuzz::Rng;

    #[test]
    fn legacy_seed_keeps_constructor_and_reverse_destructor_order() {
        let plan = Plan::generate(&mut Rng::new(7106521602475165645));
        assert_eq!(
            plan.expected(),
            ["u0_ctor1", "u1_ctor0", "u0_ctor0", "u1_ctor1", "main", "u0_dtor0", "u1_dtor0", "u0_dtor1"]
        );
    }

    #[test]
    fn extraction_and_equal_priorities_follow_link_order() {
        let mut plan = Plan {
            units: [None, Some(65535), Some(101)]
                .into_iter()
                .enumerate()
                .map(|(index, written)| vec![Entry { kind: Kind::Constructor, name: index.to_string(), written }])
                .collect(),
            order: vec![1, 0, 2],
            archived: Some(2),
            touched: vec![],
            whole_archive: false,
            staged: false,
            gc: true,
        };
        assert_eq!(plan.expected(), ["1", "0", "main"]);
        plan.whole_archive = true;
        assert_eq!(plan.expected(), ["2", "1", "0", "main"]);
        plan.whole_archive = false;
        plan.touched.push(2);
        assert_eq!(plan.expected(), ["2", "1", "0", "main"]);
    }
}

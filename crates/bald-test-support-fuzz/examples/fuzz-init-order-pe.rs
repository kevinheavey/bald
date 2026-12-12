//! Check .CRT$X* lexical ordering, stable ties and associated inline initializers.
pub mod pe_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::Rng;
use pe_shared::{Case, Entry, KERNEL32, Outcome, Section, WRITE, add_entry, include_asm, pick_units};
use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;
const TABLES: [&str; 3] = ["XI", "XC", "XT"];

fn unit_source(unit: usize, sections: &[Section]) -> String {
    let mut s = format!("extern int log_[]; extern int log_n;\nint anchor_{unit}(void) {{ return {unit}; }}\n");
    let mut asm = vec![];
    for sec in sections {
        let label = format!(".CRT${}{}", sec.table, sec.suffix);
        for entry in &sec.entries {
            s.push_str(&format!("void {}(void) {{ log_[log_n++] = {}; }}\n", entry.function, entry.id));
        }
        if let Some(index) = sec.inline {
            let name = format!("inline_{index}");
            asm.extend([
                format!(".section .data,\"dw\",discard,{name}"),
                format!(".globl {name}"),
                ".p2align 2".into(),
                format!("{name}: .long 7"),
                format!(".section {label},\"dr\",associative,{name}"),
            ]);
        } else {
            asm.push(format!(".section {label},\"dr\""));
        }
        asm.push(".p2align 3".into());
        asm.extend(sec.entries.iter().map(|entry| format!(".quad {}", entry.function)));
    }
    s + &include_asm(&asm)
}

fn entry_source(anchors: &[usize], inlines: &[usize]) -> String {
    let mut asm = vec![];
    for table in TABLES {
        for end in ["A", "Z"] {
            let name = format!("__{table}_{end}").to_lowercase();
            asm.extend([
                format!(".section .CRT${table}{end},\"dr\""),
                ".p2align 3".into(),
                format!(".globl {name}"),
                format!("{name}: .quad 0"),
            ]);
        }
    }
    let mut s = WRITE.to_owned();
    s.push_str("int log_[1024]; int log_n; typedef void (*fn)(void);\nextern fn __xi_a[], __xi_z[], __xc_a[], __xc_z[], __xt_a[], __xt_z[];\n");
    for i in anchors {
        s.push_str(&format!("int anchor_{i}(void);\n"));
    }
    for i in inlines {
        s.push_str(&format!("extern int inline_{i};\n"));
    }
    s.push_str(
        r#"static void walk(fn *at, fn *end) {
  __asm__ volatile("" : "+r"(at), "+r"(end));
  for (; at < end; at++) if (*at) (*at)();
}
void mainCRTStartup(void) {
  walk(__xi_a, __xi_z);
  walk(__xc_a, __xc_z);
  volatile int used = 0;
"#,
    );
    for i in anchors {
        s.push_str(&format!("used += anchor_{i}();\n"));
    }
    for i in inlines {
        s.push_str(&format!("used += inline_{i};\n"));
    }
    s.push_str("walk(__xt_a, __xt_z);\nfor (int i=0;i<log_n;i++) put_number(log_[i]);\nExitProcess(log_n);\n}\n");
    s + &include_asm(&asm)
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let count = r.int(2, 5);
    let inline_count = if c.gnu.is_some() { 0 } else { r.int(0, 3) };
    let (mut order, archived) = pick_units(count, r);
    let mut definers = BTreeMap::new();
    for index in 0..inline_count {
        let mut owners = BTreeSet::from([r.choice(&order)]);
        owners.extend((0..count).filter(|_| r.chance(0.4)));
        definers.insert(index, owners);
    }
    let mut units = vec![];
    for unit in 0..count {
        let mut sections = vec![];
        for slot in 0..r.int(1, 4) {
            let table = r.choice(&TABLES);
            let suffix = r.choice(&["B", "L", "M", "T", "U", "U", "U", "UA", "U1", "Y"]);
            let entry = Entry { function: format!("u{unit}_s{slot}"), id: 100 * (unit + 1) + slot };
            add_entry(&mut sections, table, suffix, entry);
        }
        for (&index, owners) in &definers {
            if owners.contains(&unit) {
                let entry = Entry { function: format!("u{unit}_inline{index}"), id: 10000 + 100 * (unit + 1) + index };
                sections.insert(
                    r.below(sections.len() + 1),
                    Section { table: "XC", suffix: "U", inline: Some(index), entries: vec![entry] },
                );
            }
        }
        c.c(&format!("unit-{unit}"), &unit_source(unit, &sections))?;
        units.push(sections);
    }
    let anchors: Vec<_> = archived.iter().copied().filter(|_| r.chance(0.6)).collect();
    let gc = r.chance(0.5);
    let used: Vec<_> = (0..inline_count).filter(|_| !gc || r.chance(0.6)).collect();
    c.c("entry", &entry_source(&anchors, &used))?;
    r.shuffle(&mut order);
    let gnu_format = c.gnu.is_some() && r.chance(0.5);
    let mut loaded = order.clone();
    if c.gnu.is_some() && !gnu_format {
        loaded.extend(anchors.iter().rev().copied());
    } else {
        loaded.extend(&anchors);
    }
    let selected: BTreeMap<_, _> =
        definers.iter().map(|(&index, owners)| (index, *loaded.iter().find(|u| owners.contains(u)).unwrap())).collect();
    let mut expected = vec![];
    for table in TABLES {
        let mut items = vec![];
        for (pos, &unit) in loaded.iter().enumerate() {
            for (created, s) in units[unit].iter().enumerate() {
                if s.table != table || s.inline.is_some_and(|i| selected[&i] != unit || !used.contains(&i)) {
                    continue;
                }
                for (slot, e) in s.entries.iter().enumerate() {
                    items.push(((s.suffix, pos, s.inline.is_some(), created, slot), e.id));
                }
            }
        }
        items.sort_unstable();
        expected.extend(items.into_iter().map(|(_, id)| id));
    }
    let mut args = c.crt_flags(gc);
    c.units(&mut args, &order, &archived, gnu_format)?;
    args.push(c.kernel(KERNEL32)?);
    c.manifest(serde_json::json!({"arch":c.arch,"mode":out.mode,"gc":gc,"units":units,"archived":archived,"anchors":anchors,"order":order,"definers":definers,"used_inlines":used,"selected":selected,"expected":expected,"arguments":args}))?;
    let want = (expected.len() as u32, expected.iter().map(|id| format!("{id} ")).collect::<String>());
    c.link_pair(&args, out, |image, _| {
        let got = c.execute(image)?;
        ensure!(got == want, "printed {got:?}, expected {want:?}");
        Ok(())
    })
}
fn main() -> ExitCode {
    pe_shared::launch("init-order-pe", exercise)
}

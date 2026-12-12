//! Compare TLS layout, callback order, and writes across translation units.
pub mod pe_shared;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::Rng;
use pe_shared::{Case, Entry, KERNEL32, Outcome, Section, WRITE, add_entry, include_asm, pick_units};
use serde::Serialize;
use std::process::ExitCode;

const THREADS: &str = r#"__declspec(dllimport) void *__stdcall CreateThread(void *, unsigned long long,
    unsigned long (__stdcall *)(void *), void *, unsigned long, unsigned long *);
__declspec(dllimport) unsigned long __stdcall WaitForSingleObject(void *, unsigned long);
"#;

const TLSSUP: &str = r#"__asm__(".section .tls,\"dw\"\n.globl _tls_start\n_tls_start: .byte 0\n"
".section .tls$ZZZ,\"dw\"\n.globl _tls_end\n_tls_end: .byte 0\n"
".data\n.globl _tls_index\n.p2align 2\n_tls_index: .long 0\n"
".section .CRT$XLA,\"dr\"\n.p2align 3\n.globl __xl_a\n__xl_a: .quad 0\n"
".section .CRT$XLZ,\"dr\"\n.p2align 3\n.globl __xl_z\n__xl_z: .quad 0\n"
".section .rdata$T,\"dr\"\n.p2align 3\n.globl _tls_used\n"
"_tls_used: .quad _tls_start, _tls_end, _tls_index, __xl_a+8\n.long 0, 0\n");
"#;

#[derive(Serialize)]
struct Variable {
    id: usize,
    unit: usize,
    align: u64,
    init: i32,
}
#[derive(Serialize)]
struct Touch {
    operations: Vec<(usize, &'static str)>,
}

fn unit_source(unit: usize, vars: &[Variable], touch: &Touch, callbacks: &[Section]) -> String {
    let mut s = String::from(WRITE) + "extern int log_[]; extern int log_n;\n";
    for v in vars {
        s.push_str(&format!("_Thread_local int t_{} __attribute__((aligned({}))) = {};\n", v.id, v.align, v.init));
    }
    let mut externs: Vec<_> =
        touch.operations.iter().map(|&(i, _)| i).filter(|&id| !vars.iter().any(|v| v.id == id)).collect();
    externs.sort_unstable();
    for i in externs {
        s.push_str(&format!("extern _Thread_local int t_{i};\n"));
    }
    s.push_str(&format!("int u{unit}_touch(int k) {{\n"));
    let mut terms = vec![];
    for &(i, op) in &touch.operations {
        let factor = if op == "scale" { " * 3" } else { "" };
        s.push_str(&format!("t_{i} = t_{i}{factor} + k;\n"));
        terms.push(format!("t_{i}"));
    }
    s.push_str(&format!("return {}; }}\n", terms.join(" + ")));
    let mut asm = vec![];
    for section in callbacks {
        asm.extend([format!(".section .CRT$XL{},\"dr\"", section.suffix), ".p2align 3".to_owned()]);
        for e in &section.entries {
            s.push_str(&format!("void __stdcall {}(void *module, unsigned long reason, void *reserved) {{ if (reason) {{ log_[log_n++] = {}; t_{} += 2; }} else put_number(-{}); }}\n",e.function,e.id,vars[0].id,e.id));
            asm.push(format!(".quad {}", e.function));
        }
    }
    if !asm.is_empty() {
        s.push_str(&include_asm(&asm));
    }
    s
}
fn entry_source(shown: &[&Variable], touches: &[(usize, i32)], native: bool) -> String {
    let mut s = String::from(WRITE);
    if native {
        s.push_str(THREADS);
    }
    s.push_str("int log_[256]; int log_n;\n");
    let mut show = String::new();
    for v in shown {
        s.push_str(&format!("extern _Thread_local int t_{};\n", v.id));
        show.push_str(&format!("put_number(t_{});\n", v.id));
    }
    let mut sequence = show.clone();
    for &(unit, k) in touches {
        s.push_str(&format!("int u{unit}_touch(int);\n"));
        sequence.push_str(&format!("put_number(u{unit}_touch({k}));\n"));
    }
    sequence.push_str(&show);
    if native {
        s.push_str("static unsigned long __stdcall worker(void *);\n");
    }
    s.push_str("void mainCRTStartup(void) {\nfor (int i=0;i<log_n;i++) put_number(log_[i]);\nput(\"| \",2);\n");
    s.push_str(&sequence);
    if native {
        s.push_str("put(\"| \",2);\nWaitForSingleObject(CreateThread(0,0,worker,0,0,0),0xffffffff);\nput(\"| \",2);\n");
        s.push_str(&show);
    }
    s.push_str("ExitProcess(log_n);\n}\n");
    if native {
        s.push_str("static unsigned long __stdcall worker(void *unused) {\n");
        s.push_str(&sequence);
        s.push_str("return 0;\n}\n");
    }
    s + TLSSUP
}

fn model(
    variables: &[Vec<Variable>],
    operations: &[Touch],
    callbacks: &[Vec<Section>],
    loaded: &[usize],
    shown: &[&Variable],
    touches: &[(usize, i32)],
    native: bool,
) -> (u32, String) {
    let mut ordered = vec![];
    for (pos, &unit) in loaded.iter().enumerate() {
        for sec in &callbacks[unit] {
            for e in &sec.entries {
                ordered.push(((sec.suffix, pos), e.id, unit));
            }
        }
    }
    ordered.sort_by_key(|item| item.0);
    let mut state: Vec<_> = variables.iter().flatten().map(|v| v.init).collect();
    let mut text = String::new();
    for &(_, id, unit) in &ordered {
        text.push_str(&format!("{id} "));
        state[variables[unit][0].id] += 2;
    }
    let show = |state: &[i32]| shown.iter().map(|v| format!("{} ", state[v.id])).collect::<String>();
    let mut sequence = show(&state);
    for &(unit, k) in touches {
        let mut total = 0i32;
        for &(i, op) in &operations[unit].operations {
            let factor = if op == "scale" { 3 } else { 1 };
            state[i] = state[i].wrapping_mul(factor).wrapping_add(k);
            total = total.wrapping_add(state[i]);
        }
        sequence.push_str(&format!("{total} "));
    }
    let last = show(&state);
    sequence.push_str(&last);
    text.push_str(&format!("| {sequence}"));
    if native {
        text.push_str(&format!("| {sequence}| {last}"));
    }
    for &(_, id, _) in &ordered {
        text.push_str(&format!("-{id} "));
    }
    (ordered.len() as u32 * if native { 3 } else { 1 }, text)
}

// Archive extraction order is linker-specific. Only callbacks from extracted
// members may change places, and detach must follow the same permutation.
fn archive_order(got: &str, want: &str, anchors: &[usize]) -> bool {
    let (Some((attached, rest)), Some((expect, body))) = (got.split_once("| "), want.split_once("| ")) else {
        return false;
    };
    let mut a: Vec<_> = attached.split_whitespace().collect();
    let mut b: Vec<_> = expect.split_whitespace().collect();
    if a.iter().zip(&b).any(|(i, j)| {
        i != j && !i.parse::<usize>().ok().and_then(|x| (x / 100).checked_sub(1)).is_some_and(|u| anchors.contains(&u))
    }) {
        return false;
    }
    let detach = |ids: &[&str]| ids.iter().map(|id| format!("-{id} ")).collect::<String>();
    let Some(run) = rest.strip_suffix(&detach(&a)) else { return false };
    if body.strip_suffix(&detach(&b)) != Some(run) {
        return false;
    }
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let count = r.int(2, 5);
    let (mut order, archived) = pick_units(count, r);
    let mut id = 0;
    let mut vars = vec![];
    for unit in 0..count {
        let mut own = vec![];
        for _ in 0..r.int(1, 3) {
            own.push(Variable {
                id,
                unit,
                align: r.choice(&[4, 4, 8, 16, 32, 64]),
                init: r.choice(&[0, 0, 1, 2, 5, 9]),
            });
            id += 1;
        }
        vars.push(own);
    }
    let mut operations = vec![];
    let mut callbacks = vec![];
    for unit in 0..count {
        let mut reachable: Vec<_> = vars[unit].iter().map(|v| v.id).collect();
        for &u in &order {
            if u != unit {
                reachable.extend(vars[u].iter().map(|v| v.id));
            }
        }
        let n = r.int(1, 3.min(reachable.len()));
        let touch = Touch {
            operations: r.sample(&reachable, n).into_iter().map(|i| (i, r.choice(&["scale", "add"]))).collect(),
        };
        let mut sections = vec![];
        for slot in 0..r.choice(&[0, 1, 1, 2]) {
            let suffix = r.choice(&["B", "L", "M", "T", "U", "U", "UA", "U1", "Y"]);
            add_entry(
                &mut sections,
                "XL",
                suffix,
                Entry { function: format!("u{unit}_cb{slot}"), id: 100 * (unit + 1) + slot },
            );
        }
        c.c(&format!("unit-{unit}"), &unit_source(unit, &vars[unit], &touch, &sections))?;
        operations.push(touch);
        callbacks.push(sections);
    }
    let anchors: Vec<_> = archived.iter().copied().filter(|_| r.chance(0.6)).collect();
    let choices: Vec<_> = order.iter().chain(&anchors).copied().collect();
    r.shuffle(&mut order);
    let mut loaded = order.clone();
    loaded.extend(&anchors);
    let mut touches: Vec<_> = (0..r.int(2, 6)).map(|_| (r.choice(&choices), r.int(1, 4) as i32)).collect();
    for &unit in &anchors {
        if !touches.iter().any(|&(u, _)| unit == u) {
            touches.push((unit, 1));
        }
    }
    let shown: Vec<_> = vars.iter().flatten().filter(|v| loaded.contains(&v.unit)).collect();
    c.c("entry", &entry_source(&shown, &touches, c.native))?;
    let (logged, mut expected) = model(&vars, &operations, &callbacks, &loaded, &shown, &touches, c.native);
    let gc = r.chance(0.5);
    let mut args = c.crt_flags(gc);
    if c.gnu.is_some() {
        args.extend(["-u".into(), "_tls_used".into()]);
    }
    c.units(&mut args, &order, &archived, c.gnu.is_some())?;
    let mut imports = KERNEL32.to_vec();
    if c.native {
        imports.extend(["CreateThread", "WaitForSingleObject"]);
    }
    args.push(c.kernel(&imports)?);
    c.manifest(serde_json::json!({"arch":c.arch,"mode":out.mode,"gc":gc,"variables":vars,"archived":archived,"anchors":anchors,"order":order,"touches":touches,"touch_operations":operations,"callbacks":callbacks,"expected":expected,"arguments":args}))?;
    c.link_pair(&args, out, |image, candidate| {
        let (code, text) = c.execute(image)?;
        ensure!(code == logged, "exit {code}, expected {logged}");
        if !candidate && text != expected && archive_order(&text, &expected, &anchors) {
            expected = text.clone();
        }
        ensure!(text == expected, "printed {text:?}, expected {expected:?}");
        let symbols = c.symbols(image, "t_[0-9]+")?;
        for v in &shown {
            let name = format!("t_{}", v.id);
            let address = symbols.get(&name).with_context(|| format!("missing {name}"))?;
            ensure!(address % v.align == 0, "misaligned {name}@{address:#x} (align {})", v.align);
        }
        Ok(())
    })
}
fn main() -> ExitCode {
    pe_shared::launch("tls-semantic-pe", exercise)
}

#[test]
fn archive_ties_are_the_only_allowed_permutation() {
    let reordered = "200 100 | 3 4 -200 -100 ";
    let expected = "100 200 | 3 4 -100 -200 ";
    assert!(archive_order(reordered, expected, &[0, 1]));
    assert!(!archive_order(reordered, expected, &[0]));
    assert!(!archive_order("200 100 | 3 4 -100 -200 ", expected, &[0, 1]));
    assert!(!archive_order("200 100 | 3 5 -200 -100 ", expected, &[0, 1]));
}

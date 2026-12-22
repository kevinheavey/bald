use serde_json::{Value, json};

use super::evaluate;

fn runtime(code: &str, input: Value) -> Value {
    evaluate(&format!("runtime = load_script(\"difftest-elf-runtime.py\")\n{code}"), input)
}

/// Bald as ld.bfd answers to GNU ld; Bald as ld.lld to either reference, or
/// to LLD's refusal; a failed or inconsistent reference skips the seed.
#[test]
#[ignore = "requires the validation Python toolchain"]
fn verdicts_follow_the_reference_rules() {
    let ok = "rc=0 7 ";
    let other = "rc=0 8 ";
    let refused = "LINKFAIL exe: out of range";
    let cases = json!([
        [{"gnu": ok, "bald-bfd": ok, "lld": ok, "bald-lld": ok}, true, "pass", ""],
        [{"gnu": ok, "bald-bfd": other, "lld": ok, "bald-lld": ok}, true, "fail", null],
        [{"gnu": ok, "bald-bfd": ok, "lld": other, "bald-lld": other}, true, "pass", "LLD and GNU ld disagree"],
        [{"gnu": ok, "bald-bfd": ok, "lld": other, "bald-lld": ok}, true, "pass", "LLD and GNU ld disagree"],
        [{"gnu": ok, "bald-bfd": ok, "lld": ok, "bald-lld": other}, true, "fail", null],
        [{"gnu": ok, "bald-bfd": ok, "lld": refused, "bald-lld": refused}, true, "pass", "LLD and GNU ld disagree"],
        [{"gnu": ok, "bald-bfd": ok, "lld": ok, "bald-lld": refused}, true, "fail", null],
        [{"gnu": ok, "bald-bfd": ok}, false, "pass", ""],
        [{"gnu": refused, "bald-bfd": ok, "lld": ok, "bald-lld": ok}, true, "skip", null],
        [{"oracle": ok, "gnu": other, "bald-bfd": other}, false, "skip", null],
        [{"oracle": ok, "gnu": ok, "bald-bfd": other}, false, "fail", null],
    ]);
    let verdicts =
        runtime("result = [list(runtime.judge(results, lld)) for results, lld, _, _ in data]", cases.clone());
    for (case, verdict) in cases.as_array().unwrap().iter().zip(verdicts.as_array().unwrap()) {
        assert_eq!(verdict[0], case[2], "{case}: {verdict}");
        if !case[3].is_null() {
            assert_eq!(verdict[1], case[3], "{case}: {verdict}");
        }
    }
}

/// A program that checks itself needs only its oracle to run: GNU ld's result
/// with the seed's options does not excuse Bald's.
#[test]
#[ignore = "requires the validation Python toolchain"]
fn a_checked_program_does_not_depend_on_gnu_ld() {
    let ok = "rc=0  ";
    let wrong = "rc=3  ";
    let refused = "LINKFAIL exe: padding";
    let cases = json!([
        [{"oracle": ok, "gnu": refused, "bald-bfd": ok, "lld": ok, "bald-lld": ok}, "pass"],
        [{"oracle": ok, "gnu": refused, "bald-bfd": refused, "lld": ok, "bald-lld": ok}, "fail"],
        [{"oracle": ok, "gnu": wrong, "bald-bfd": wrong, "lld": ok, "bald-lld": ok}, "fail"],
        [{"oracle": ok, "gnu": ok, "bald-bfd": ok, "lld": wrong, "bald-lld": wrong}, "fail"],
        [{"oracle": ok, "gnu": ok, "bald-bfd": ok, "lld": refused, "bald-lld": refused}, "pass"],
        [{"oracle": wrong, "gnu": ok, "bald-bfd": wrong, "lld": ok, "bald-lld": ok}, "skip"],
    ]);
    let verdicts = runtime("result = [runtime.judge(results, True, True)[0] for results, _ in data]", cases.clone());
    for (case, verdict) in cases.as_array().unwrap().iter().zip(verdicts.as_array().unwrap()) {
        assert_eq!(*verdict, case[1], "{case}");
    }
}

/// A seed names one program on every host, its modules list every unit once
/// with the executable last, and no family emits a TLS access that is only
/// valid within one module where the variable may live in another.
#[test]
#[ignore = "requires the validation Python toolchain"]
fn generated_programs_are_reproducible_and_well_formed() {
    let problems = runtime(
        r#"
from dataclasses import asdict
problems = []
for target in runtime.TARGETS.values():
    for family in target.families:
        for seed in range(25):
            program = runtime.generate(family, target, seed)
            where = f"{family}/{target.name}/{seed}"
            if asdict(program) != asdict(runtime.generate(family, target, seed)):
                problems.append(f"{where}: not reproducible")
            *libraries, exe = program.modules
            placed = [u for m in program.modules for u in m.units]
            if sorted(placed) != sorted(u.name for u in program.units) or exe.shared or not all(m.shared for m in libraries):
                problems.append(f"{where}: malformed modules")
            names = [m.name for m in libraries]
            for index, module in enumerate(program.modules):
                if any(dep not in names[:index] for dep in module.deps):
                    problems.append(f"{where}: {module.name} needs a later module")
            if family == "thunks" and not exe.layout:
                problems.append(f"{where}: no far sections")
            if program.checked != (family == "relax"):
                problems.append(f"{where}: only relax programs check themselves")
            across = family == "dynamic" or (family == "tls" and libraries)
            local = ("-ftls-model=local-dynamic", "-ftls-model=local-exec")
            if across and any(flag in local for u in program.units for flag in u.cflags):
                problems.append(f"{where}: module-local TLS model across modules")
result = problems
"#,
        json!(null),
    );
    assert_eq!(problems, json!([]));
}

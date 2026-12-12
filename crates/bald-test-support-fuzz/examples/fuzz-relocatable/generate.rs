//! A valid-source corpus with an independently calculated runtime result.
use super::execute;
use anyhow::Result;
use bald_test_support_fuzz::{Case, Rng, which};
use serde_json::json;
use std::collections::BTreeSet;

pub struct Inputs {
    pub objects: Vec<String>,
    pub expected: String,
    pub dead: BTreeSet<String>,
}

pub fn generate(c: &Case, rng: &mut Rng) -> Result<Inputs> {
    let target = c.target;
    let clang = target.name == "x86_64" && which("clang").is_some() && which("clang++").is_some() && rng.chance(0.5);
    let (cc, cxx) = if clang { ("clang".into(), "clang++".into()) } else { (target.cc(), target.cxx()) };
    let optimization = rng.choice(&["-O0", "-O1", "-O2"]);
    let pic = rng.choice(&["-fPIC", "-fno-pic"]);
    let debug = rng.chance(0.75);
    let mut flags = vec![optimization, pic, "-ffunction-sections", "-fdata-sections"];
    if !clang {
        flags.extend_from_slice(target.cflags);
    }
    if debug {
        flags.push("-g");
    }
    let compile = |name: &str, body: &str| -> Result<String> {
        c.write(name, body)?;
        let object = format!("{name}.o");
        let is_cpp = name.ends_with(".cpp");
        let mut cmd = c.cmd(if is_cpp { &cxx } else { &cc });
        cmd.arg("-c");
        if is_cpp {
            cmd.arg("-std=c++17");
        }
        if name == "main.cpp" {
            cmd.args([optimization, if debug { "-g" } else { "-g0" }]).args(target.cflags);
        } else {
            cmd.args(&flags);
            if name.starts_with("common-") {
                cmd.arg("-fcommon");
            }
        }
        execute(cmd.args([name, "-o", &object]), false)?;
        Ok(object)
    };
    let n = rng.int(2, 7);
    let mul = rng.int(2, 13);
    let add = rng.int(1, 31);
    let data = rng.int(3, 29);
    let template_add = rng.int(1, 23);
    let common = rng.int(2, 31);
    let tls = rng.int(2, 31);
    let weak = rng.int(7, 47);
    let strong = rng.chance(0.65);
    let selected = if strong { rng.int(53, 97) } else { weak };
    let trigger = rng.int(3, 17);
    let bonus = rng.int(19, 71);
    let archive_mul = rng.int(2, 11);
    let archive_add = rng.int(3, 37);
    c.write(
        "partial.hpp",
        format!(
            r#"#pragma once
inline int shared_data = {data};
__attribute__((noinline)) inline int shared_inline(int x) noexcept {{
  return x * {mul} + {add} + shared_data;
}}
template<int N> __attribute__((noinline)) int shared_template(int x) {{
  return x * N + {template_add};
}}
"#
        ),
    )?;
    let mut objects = vec![];
    let mut dead = BTreeSet::new();
    let mut expected = common + tls;
    let mut declarations = String::new();
    let mut calls = String::new();
    for i in 0..n {
        let arg = i + 2;
        let spec = rng.int(2, 9);
        let literal: String = (0..8).map(|_| rng.choice(b"abcdefghijklmnpqrstuvwxyz") as char).collect();
        expected += arg * mul
            + add
            + data
            + arg * spec
            + template_add
            + common
            + tls
            + selected
            + literal.as_bytes()[0] as usize;
        declarations += &format!("extern \"C\" int partial_unit_{i}(int);\n");
        calls += &format!("  value += partial_unit_{i}({arg});\n");
        for k in 0..2 {
            dead.insert(format!("dead_{i}_{k}"));
        }
        objects.push(compile(
            &format!("unit-{i}.cpp"),
            &format!(
                r#"#include "partial.hpp"
extern "C" int common_value;
extern "C" __thread int tls_value;
extern "C" int selected_value(void);
extern "C" __attribute__((noinline)) const char *unit_message_{i}(void) {{
  return "{literal}";
}}
extern "C" int partial_unit_{i}(int x) {{
  return shared_inline(x) + shared_template<{spec}>(x)
       + common_value + tls_value + selected_value()
       + (unsigned char)unit_message_{i}()[0];
}}
extern "C" __attribute__((noinline)) int dead_{i}_0(int x) {{
  return x * {spec} + 11;
}}
extern "C" __attribute__((noinline)) int dead_{i}_1(int x) {{
  return x + {spec} * 13;
}}
"#
            ),
        )?);
    }
    objects.push(compile(
        "common-one.c",
        &format!(
            "int common_value;\n__thread int tls_value = {tls};\nvoid set_common_value(int x) {{ common_value = x; }}\n"
        ),
    )?);
    objects.push(compile("common-two.c","int common_value;\nint read_common_value(void) { return common_value; }\nextern __thread int tls_value;\nint read_tls_value(void) { return tls_value; }\n")?);
    objects.push(compile("weak.c", &format!("__attribute__((weak)) int selected_value(void) {{ return {weak}; }}\n"))?);
    if strong {
        objects.push(compile("strong.c", &format!("int selected_value(void) {{ return {selected}; }}\n"))?);
    }
    // Non-default declarations must reach later definitions. Undefined
    // weak non-default references must stay local and resolve to zero.
    objects.push(if target.name == "x86_64" {
        compile("visibility-declarations.s", include_str!("visibility.s"))?
    } else {
        compile("visibility-declarations.c", include_str!("visibility.c"))?
    });
    objects.push(compile("visibility-definitions.s", include_str!("visibility.defs.s"))?);
    expected += 10;
    objects.push(compile(
        "thrower.cpp",
        &format!(
            r#"extern "C" int maybe_throw(int x) {{
  if (x == {trigger}) throw x + {bonus};
  return x - 1;
}}
"#
        ),
    )?);
    objects.push(compile(
        "archive-user.c",
        "int archive_entry(int);\nint archived_value(int x) { return archive_entry(x); }\n",
    )?);
    let mut members = [
        compile(
            "archive-helper.c",
            &format!("int archive_helper(int x) {{ return x * {archive_mul} + {archive_add}; }}\n"),
        )?,
        compile(
            "archive-entry.c",
            "int archive_helper(int);\nint archive_entry(int x) { return archive_helper(x) + 5; }\n",
        )?,
        compile("archive-unused.c", "int archive_unused(void) { return 12345; }\n")?,
    ];
    rng.shuffle(&mut members);
    execute(c.cmd(target.ar()).args(["rcs", "libpartial.a"]).args(members), false)?;
    let argument = rng.int(2, 13);
    expected += argument * archive_mul + archive_add + 5 + trigger + bonus;
    let seed = c.seed;
    compile(
        "main.cpp",
        &format!(
            r#"#include <cstdio>
{declarations}extern "C" void set_common_value(int);
extern "C" int read_common_value(void);
extern "C" int read_tls_value(void);
extern "C" int archived_value(int);
extern "C" int maybe_throw(int);
extern "C" int visibility_probe(void);
int main() {{
  set_common_value({common});
  int value = read_common_value() + read_tls_value();
  value += visibility_probe();
{calls}  value += archived_value({argument});
  try {{ value += maybe_throw({trigger}); }}
  catch (int caught) {{ value += caught; }}
  std::printf("reloc-seed={seed:016x} value=%d\n", value);
  return value == {expected} ? 0 : 1;
}}
"#
        ),
    )?;
    rng.shuffle(&mut objects);
    objects.push("libpartial.a".into());
    c.write("manifest.json",serde_json::to_vec_pretty(&json!({"seed":seed,"objects":objects,"expected":expected,"coverage":{"clang":clang,"gcc":!clang,"debug":debug,"strong":strong,"pic":pic=="-fPIC",optimization:true}}))?)?;
    Ok(Inputs { objects, expected: format!("reloc-seed={seed:016x} value={expected}\n"), dead })
}

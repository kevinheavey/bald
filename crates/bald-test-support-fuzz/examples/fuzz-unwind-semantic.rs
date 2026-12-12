//! Exercise C++ exception handling through plain, GC, ICF and partial links.
//! The generated entry point checks the identity of the catching stack frame.
use anyhow::{Context, Result};
use bald_test_support_fuzz::{Case, Rng, checked, semantic};
use serde::Serialize;
use serde_json::json;
use std::fmt::Write as _;

const TYPES: [&str; 3] = ["Alpha", "Beta", "Gamma"];

#[derive(Serialize)]
struct Frame {
    index: usize,
    catches: Option<&'static str>,
    throws: &'static str,
}

impl Frame {
    fn source(&self, depth: usize) -> Result<String> {
        let i = self.index;
        let mut source = String::from("#include \"types.h\"\n");
        let next = i + 1;
        let body = if next < depth {
            writeln!(source, "int frame_{next}(void);")?;
            format!("return frame_{next}();")
        } else {
            format!("throw {}{{{i}}};", self.throws)
        };
        if let Some(caught) = self.catches {
            writeln!(source, "int frame_{i}(void) {{\n  try {{ {body} }}")?;
            writeln!(source, "  catch (const {caught} &) {{ return {i} + 1; }}\n}}")?;
        } else {
            writeln!(source, "int frame_{i}(void) {{ {body} }}")?;
        }
        // Give the linker identical function sections to fold in the ICF run.
        for twin in ["a", "b"] {
            writeln!(source, "int twin_{i}_{twin}(void) {{ return 0; }}")?;
        }
        Ok(source)
    }
}

fn generate(rng: &mut Rng) -> Vec<Frame> {
    let depth = rng.int(2, 5);
    let throws = rng.choice(&TYPES);
    (0..depth)
        .map(|index| {
            let random_type = Some(rng.choice(&TYPES));
            let catches = if index + 1 == depth {
                rng.choice(&[None, random_type])
            } else {
                rng.choice(&[None, Some(throws), random_type])
            };
            Frame { index, catches, throws }
        })
        .collect()
}

fn winner(frames: &[Frame]) -> Option<usize> {
    // A matching handler on the throwing frame is eligible too.
    frames.iter().rposition(|frame| frame.catches == Some(frame.throws))
}

fn fixtures(c: &Case, frames: &[Frame]) -> Result<Vec<String>> {
    let mut header = String::from("#pragma once\n");
    for name in TYPES {
        writeln!(header, "struct {name} {{ int tag; }};")?;
    }
    c.write("types.h", header)?;
    let mut stems = Vec::new();
    for frame in frames {
        let stem = format!("f{}", frame.index);
        c.write(format!("{stem}.cc"), frame.source(frames.len())?)?;
        stems.push(stem);
    }
    let winner = winner(frames);
    let expected = winner.map_or(200, |i| i + 1);
    let main = format!(
        r#"#include "types.h"
#include <cstdlib>
int frame_0(void);
int main(void) {{
  int caught;
  try {{ caught = frame_0(); }}
  catch (...) {{ caught = 200; }}
  return caught == {expected} ? 0 : 1;
}}
"#
    );
    c.write("main.cc", main)?;
    stems.push("main".into());
    let manifest = json!({
        "frames": frames, "thrown": frames[0].throws, "winner": winner, "expected_caught": expected,
        "arch": c.target.name, "mode": c.mode,
        "coverage": {
            (format!("arch_{}", c.target.name)): true,
            (format!("mode_{}", c.mode)): true,
            "escapes_to_main": winner.is_none(),
            "caught_midchain": winner.is_some_and(|i| i > 0),
            "caught_at_top": winner == Some(0),
            "deep_chain": frames.len() >= 4,
        }
    });
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    Ok(stems)
}

fn check(c: &Case, objects: &[String], candidate: bool) -> Result<()> {
    let name = if candidate { "bald" } else { "reference" };
    let driver = c.driver(candidate)?;
    let base = || {
        let mut cmd = c.cmd(c.target.cxx());
        cmd.args(&driver).arg("-O1");
        cmd
    };
    let execute = |output: &str| -> Result<()> {
        checked(&mut c.program(output), 30, candidate)
            .with_context(|| format!("{output} aborted or reported the wrong handler"))?;
        Ok(())
    };
    for (label, flag) in [("plain", None), ("gc", Some("-Wl,--gc-sections")), ("icf", Some("-Wl,--icf=all"))] {
        // GNU ld does not provide ICF. The program still checks Bald's result.
        if label == "icf" && !candidate && c.mode == "gnu" {
            continue;
        }
        let output = format!("{name}-{label}");
        checked(base().args(["-o", &output]).args(objects).args(flag), 60, candidate)?;
        execute(&output)?;
    }

    // Keep main separate so frame tables must survive both link stages.
    let partial = format!("{name}-partial.o");
    let (main, frames) = objects.split_last().context("missing main.o")?;
    checked(base().args(["-r", "-nostdlib", "-o", &partial]).args(frames), 60, candidate)?;
    let output = format!("{name}-rel");
    checked(base().args(["-o", &output, &partial, main]), 60, candidate)?;
    execute(&output)
}

fn main() {
    semantic("semantic unwind", &["g++"], |c, rng| {
        let frames = generate(rng);
        let mut objects = Vec::new();
        for stem in fixtures(c, &frames)? {
            let object = format!("{stem}.o");
            checked(
                c.cmd(c.target.cxx()).args([
                    "-O1",
                    "-fPIC",
                    "-ffunction-sections",
                    "-fdata-sections",
                    "-c",
                    "-o",
                    &object,
                    &format!("{stem}.cc"),
                ]),
                60,
                false,
            )?;
            objects.push(object);
        }
        check(c, &objects, false)?;
        check(c, &objects, true)
    });
}

#[cfg(test)]
mod tests {
    use super::{generate, winner};
    use bald_test_support_fuzz::Rng;

    #[test]
    fn legacy_seed_keeps_frame_sequence_and_handler() {
        let frames = generate(&mut Rng::new(7106521602475165645));
        assert_eq!(frames.len(), 2);
        assert_eq!(frames[1].throws, "Beta");
        assert_eq!(frames[1].catches, Some("Gamma"));
        assert_eq!(winner(&frames), Some(0));
    }

    #[test]
    fn innermost_handler_wins_including_throwing_frame() {
        let mut frames = generate(&mut Rng::new(42));
        for frame in &mut frames {
            frame.catches = None;
        }
        assert_eq!(winner(&frames), None);
        for i in 0..frames.len() {
            frames[i].catches = Some(frames[i].throws);
            assert_eq!(winner(&frames), Some(i));
        }
    }
}

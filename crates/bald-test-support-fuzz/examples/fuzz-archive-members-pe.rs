//! Compare loaded member markers, independent of archive extraction order.
pub mod pe_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Rng, run};
use pe_shared::{Case, Outcome};
use std::{collections::BTreeSet, fs, process::ExitCode};

fn object(c: &Case<'_>, stem: &str, defines: &[String], references: &[String], libs: &[usize]) -> Result<String> {
    let mut s = String::new();
    if !libs.is_empty() {
        s.push_str(".section .drectve,\"yn\"\n.ascii \"");
        for lib in libs {
            s.push_str(&format!(" /DEFAULTLIB:lib{lib}.lib"));
        }
        s.push_str("\"\n");
    }
    s.push_str(".text\n");
    for name in defines {
        s.push_str(&format!(".globl {name}\n{name}:\n  retq\n"))
    }
    if !references.is_empty() {
        s.push_str(".data\n");
    }
    for name in references {
        s.push_str(&format!(".quad {name}\n"));
    }
    c.asm(stem, &s)
}

fn some<T: Clone>(r: &mut Rng, items: &[T], lo: usize, hi: usize) -> Vec<T> {
    let k = r.int(lo, hi.min(items.len()));
    r.sample(items, k)
}

fn generate(c: &Case<'_>, r: &mut Rng) -> Result<Vec<String>> {
    let count = r.int(2, 5);
    let mut names: Vec<_> = (0..r.int(4, 12)).map(|i| format!("s{i}")).collect();
    let roll = r.random();
    let inferred = roll >= 0.7;
    if inferred {
        let mains = ["main", "wmain", "WinMain", "wWinMain"].map(String::from);
        names.extend(some(r, &mains, 1, 4));
        let mut startup = vec![];
        for (i, main) in mains.into_iter().enumerate() {
            let stem = format!("m{count}_{i}");
            startup.push(object(c, &stem, &[format!("{main}CRTStartup"), format!("member_{stem}")], &[main], &[])?);
        }
        c.archive(&format!("lib{count}.lib"), &startup, false)?;
    }
    let libs: Vec<_> = (0..count + usize::from(inferred)).collect();
    for lib in 0..count {
        let mut members = vec![];
        for i in 0..r.int(1, 4) {
            let mut defs = some(r, &names, 1, 2);
            let mut refs = some(r, &names, 0, 2);
            refs.retain(|name| !defs.contains(name));
            let named = if r.chance(0.5) { some(r, &libs, 0, 2) } else { vec![] };
            let stem = format!("m{lib}_{i}");
            defs.push(format!("member_{stem}"));
            members.push(object(c, &stem, &defs, &refs, &named)?);
        }
        c.archive(&format!("lib{lib}.lib"), &members, false)?;
    }
    let mut objects = vec![];
    for i in 0..r.int(1, 3) {
        let mut named = some(r, &libs[..count], 1, 3);
        if inferred && i == 0 && r.chance(0.5) {
            named.push(count);
        }
        objects.push(object(c, &format!("o{i}"), &[format!("own{i}")], &some(r, &names, 1, 3), &named)?);
    }
    let mut args = if inferred {
        r.choice(&[vec!["/subsystem:console"], vec!["/subsystem:windows"], vec![]])
    } else if roll < 0.5 {
        vec!["/dll", "/noentry"]
    } else {
        vec!["/entry:own0", "/subsystem:console"]
    };
    args.extend(["/machine:x64", "/force:unresolved"]);
    if r.chance(0.5) {
        args.push("/force:multiple");
    }
    args.push("/opt:noref");
    Ok(args.into_iter().map(String::from).chain(objects).collect())
}
fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let args = generate(c, r)?;
    let marker = regex_lite::Regex::new(r"^member_m[0-9]+_[0-9]+$")?;
    let mut reference = BTreeSet::new();
    for (label, candidate) in [("lld", false), ("bald", true)] {
        out.candidate = candidate;
        let map = format!("{label}.map");
        let result =
            run(c.link_cmd(candidate).args(&args).arg(format!("/out:{label}.dll")).arg(format!("/map:{map}")), 60)?;
        if !result.status.success() {
            let msg = String::from_utf8_lossy(&result.stderr);
            if !candidate
                && (result.status.code().is_none_or(|code| code as u32 == 0xc0000005)
                    || msg.contains("subsystem must be defined")
                    || (!args.iter().any(|a| a == "/force:multiple") && msg.contains("duplicate symbol")))
            {
                out.rejected = true;
                return Ok(());
            }
            anyhow::bail!("{label} rejected case ({}): {msg}", result.status);
        }
        c.audit(&format!("{label}.dll"))?;
        let members: BTreeSet<_> = fs::read_to_string(c.dir.join(map))?
            .split_whitespace()
            .filter(|s| marker.is_match(s))
            .map(str::to_owned)
            .collect();
        if candidate {
            ensure!(
                members == reference,
                "only lld-link loads {:?}, only bald {:?}",
                &reference - &members,
                &members - &reference
            );
        } else {
            reference = members;
        }
    }
    Ok(())
}
fn main() -> ExitCode {
    pe_shared::launch("archive-members-pe", exercise)
}

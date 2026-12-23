//! Random combinations of lld-link's options for a set of objects.
use crate::options_pe::model::{File, Machine, Model};
use crate::pe_shared::Case;
use anyhow::Result;
use bald_test_support_fuzz::Rng;
use std::fs;

pub struct Command {
    pub arguments: Vec<String>,
    /// Added for Bald alone, as LLD would ignore them.
    pub bald: Vec<String>,
}

/// The name without the decoration that i386 adds to C names.
fn plain(machine: Machine, name: &str) -> &str {
    if machine == Machine::X86 { name.strip_prefix('_').unwrap_or(name) } else { name }
}

pub fn build(c: &Case<'_>, m: &mut Model, r: &mut Rng) -> Result<Command> {
    let mut a: Vec<String> = Vec::new();
    let dll = r.chance(0.35);
    if dll {
        a.push("/dll".into());
        if r.chance(0.3) {
            a.push("/noentry".into());
        }
        if r.chance(0.3) {
            a.push("/implib:named.lib".into());
        }
    }
    if !a.iter().any(|x| x == "/noentry") {
        a.push("/entry:start".into());
    }
    a.push("/nodefaultlib".into());
    if r.chance(0.8) {
        a.push(format!("/machine:{}", c.arch));
    }
    if r.chance(0.25) {
        m.guard(r);
    }
    header(m, r, &mut a);
    layout(m, r, &mut a);
    let mut directives: Vec<String> = Vec::new();
    names(c, m, r, dll, &mut a, &mut directives)?;
    tables(c, m, r, &mut a)?;
    // Directives come from an object as well as from the command.
    if !directives.is_empty() {
        let at = r.below(m.objects.len());
        m.objects[at].section(".drectve", directives.join(" ").into_bytes(), 0x0010_0a00, 0);
        m.features.insert("directives");
    }
    inputs(c, m, r, &mut a)?;
    let mut bald = vec![format!("--threads={}", r.choice(&[1, 4]))];
    if r.chance(0.3) {
        bald.push("--incremental".into());
        // This layout keeps what nothing refers to, unless asked not to.
        if !a.iter().any(|x| x.starts_with("/opt:ref")) {
            a.push("/opt:noref".into());
        }
    }
    Ok(Command { arguments: a, bald })
}

fn header(m: &Model, r: &mut Rng, a: &mut Vec<String>) {
    let subsystem =
        r.choice(&["console", "console", "windows", "native", "boot_application", "efi_application", "posix"]);
    let version = r.choice(&["", "", ",6.2", ",10.0", ",5"]);
    a.push(format!("/subsystem:{subsystem}{version}"));
    for (name, chance) in [
        ("/highentropyva", 0.2),
        ("/nxcompat", 0.2),
        ("/tsaware", 0.2),
        ("/allowbind", 0.15),
        ("/allowisolation", 0.15),
        ("/appcontainer", 0.1),
        ("/integritycheck", 0.1),
        ("/cetcompat", 0.1),
        ("/dynamicbase", 0.25),
        ("/largeaddressaware", 0.2),
    ] {
        if r.chance(chance) {
            let no = r.chance(0.6);
            a.push(format!("{name}{}", if no { ":no" } else { "" }));
        }
    }
    let optional: &[(&str, f64)] = &[
        ("/fixed", 0.15),
        ("/driver", 0.05),
        ("/driver:wdm", 0.03),
        ("/driver:uponly", 0.03),
        ("/swaprun:cd,net", 0.05),
        ("/release", 0.15),
        ("/brepro", 0.1),
        ("/timestamp:12345678", 0.1),
        ("/osversion:7.3", 0.1),
        ("/version:3.21", 0.1),
        ("/dependentloadflag:0x800", 0.1),
        ("/cetcompatstrict", 0.05),
        ("/cetipvalidationrelaxed", 0.03),
        ("/cetdynamicapisinproc", 0.03),
        ("/emitpogophaseinfo", 0.05),
        ("/nodbgdirmerge", 0.1),
        ("/build-id", 0.15),
        ("/debug", 0.15),
        ("/debug:symtab", 0.1),
        ("/debug:dwarf", 0.1),
        ("/pdbaltpath:%_PDB%", 0.05),
        ("/functionpadmin", 0.05),
        ("/functionpadmin:7", 0.03),
        ("/map", 0.05),
        ("/lldmap", 0.05),
        ("/lldmingw", 0.05),
        ("/threads:2", 0.05),
    ];
    for &(name, chance) in optional {
        if r.chance(chance) {
            a.push(name.into());
        }
    }
    if m.machine == Machine::Arm64 {
        a.retain(|x| x != "/dynamicbase:no" && x != "/fixed" && x != "/functionpadmin");
    }
    if a.iter().any(|x| x == "/fixed") {
        a.retain(|x| x != "/dynamicbase");
    }
    if a.iter().any(|x| x.starts_with("/functionpadmin")) && r.chance(0.5) {
        a.push("/hotpatchcompatible".into());
    }
    // Objects must be marked as safe, which `guard` does for most of them.
    if m.machine == Machine::X86 && !(m.features.contains("guard") && r.chance(0.3)) {
        a.push("/safeseh:no".into());
    }
    for name in ["/stack", "/heap"] {
        if r.chance(0.2) {
            a.push(format!("{name}:{}", r.choice(&["0x200000", "65536,8192", "1048576,1048576", "4096", "0x10001,3"])));
        }
    }
    if r.chance(0.25) {
        a.push(format!("/base:{}", r.choice(&["0x10000", "0x400000", "0x10000000", "0x7fff0000", "0x60000000"])));
    }
}

fn layout(m: &mut Model, r: &mut Rng, a: &mut Vec<String>) {
    if r.chance(0.15) {
        a.push(format!("/align:{}", r.choice(&[4096, 8192, 16384, 65536, 0x20_0000])));
    }
    if r.chance(0.2) {
        a.push(format!("/filealign:{}", r.choice(&[512, 1024, 4096])));
    }
    if r.chance(0.6) {
        a.push(format!(
            "/opt:{}",
            r.choice(&["ref", "noref", "icf", "noicf", "ref,icf", "noref,icf", "ref,icf=1", "ref,noicf"])
        ));
    }
    const FROM: &[&str] = &[
        ".rdata",
        ".mine",
        ".robin",
        "plain",
        ".averylongsectionname",
        ".xdata",
        ".CRX",
        ".x",
        ".pdata",
        ".CRT",
        ".code",
    ];
    for _ in 0..r.choice(&[0, 0, 0, 1, 2]) {
        let from = r.choice(FROM);
        let to = if from == ".code" { ".text" } else { r.choice(&[".data", ".rdata", ".text", ".new", ".mine"]) };
        // LLD makes the new section writable if /lldmingw merges .ctors into it too.
        if from == ".rdata" && a.iter().any(|x| x == "/lldmingw") {
            continue;
        }
        a.push(format!("/merge:{from}={to}"));
        m.features.insert("merge");
    }
    for _ in 0..r.choice(&[0, 0, 0, 1, 2]) {
        let name = r.choice(&[".mine", ".robin", "plain", ".rdata", ".data", ".text", ".averylongsectionname", ".x"]);
        // Taking away what the items or the loader need makes a bad image.
        let attributes: &[&str] = match name {
            ".text" => &["er", "erw", "erk", "ers"],
            ".data" => &["rw", "rws", "erw", "rwk", "rwp"],
            ".rdata" => &["r", "rw", "rs"],
            // The constants may have merged into it.
            _ if m.features.contains("merge") => &["rw", "r", "erw", "rws", "rwd"],
            _ => &["rw", "r", "erw", "rws", "rwd", "er", "rwk", "rwp", "s"],
        };
        a.push(format!("/section:{name},{}", r.choice(attributes)));
        m.features.insert("section");
    }
}

fn names(
    c: &Case<'_>,
    m: &mut Model,
    r: &mut Rng,
    dll: bool,
    a: &mut Vec<String>,
    directives: &mut Vec<String>,
) -> Result<()> {
    let machine = m.machine;
    let symbols: Vec<(String, bool)> =
        (m.functions.iter().map(|n| (n.clone(), false))).chain(m.variables.iter().map(|n| (n.clone(), true))).collect();
    if symbols.is_empty() {
        return Ok(());
    }
    let mut definition = String::new();
    let mut ordinal = r.choice(&[0, 0, 100]);
    let count = if dll { r.int(0, 6) } else { r.choice(&[0, 0, 0, 1, 2]) };
    let picked: Vec<_> = r.sample(&symbols, count.min(symbols.len()));
    for (i, (name, data)) in picked.iter().enumerate() {
        m.features.insert("exports");
        // Directives name symbols as objects do.
        let route = r.below(3);
        let name = if route == 0 { name } else { plain(machine, name) };
        let alias = if r.chance(0.3) { format!("alias{i}") } else { String::new() };
        let mut suffix = String::new();
        if r.chance(0.3) {
            ordinal += r.int(1, 5);
            suffix.push_str(&format!(",@{ordinal}"));
            if r.chance(0.5) {
                suffix.push_str(",NONAME");
            }
        }
        if *data {
            suffix.push_str(",DATA");
        }
        if r.chance(0.1) {
            suffix.push_str(",PRIVATE");
        }
        let option = match (alias.is_empty(), r.below(5)) {
            (false, 0) => format!("/export:{alias}=other.fn{i}{suffix}"),
            (false, _) => format!("/export:{alias}={name}{suffix}"),
            _ => format!("/export:{name}{suffix}"),
        };
        match route {
            0 => directives.push(option),
            1 if !option.contains("NONAME") => {
                let entry = option[8..].replacen(',', " ", 9);
                definition.push_str(&format!("  {entry}\n"));
            }
            _ => a.push(option),
        }
    }
    if !definition.is_empty() {
        let head = r.choice(&[
            "",
            "LIBRARY renamed.dll\n",
            "STACKSIZE 0x200000\n",
            "VERSION 4.5\n",
            "HEAPSIZE 0x200000,0x2000\n",
        ]);
        fs::write(c.dir.join("exports.def"), format!("{head}EXPORTS\n{definition}"))?;
        a.push("/def:exports.def".into());
        m.features.insert("definition");
    }
    let names: Vec<String> = symbols.iter().map(|(n, _)| n.clone()).collect();
    if r.chance(0.15) {
        a.push(format!("/include:{}", r.choice(&names)));
    }
    if r.chance(0.1) {
        directives.push(format!("/include:{}", r.choice(&names)));
    }
    if r.chance(0.1) {
        a.push(format!("/alternatename:absent={}", r.choice(&names)));
        a.push("/include:absent".into());
        if r.chance(0.5) {
            a.push("/alternatename:also_absent=absent".into());
            a.push("/include:also_absent".into());
        }
    }
    if r.chance(0.2) {
        let k = r.int(1, names.len().min(6));
        let mut lines: Vec<_> = r.sample(&names, k).iter().map(|n| plain(machine, n).to_owned()).collect();
        lines.push("missing_from_the_link".into());
        fs::write(c.dir.join("order.txt"), lines.join("\n"))?;
        a.push("/order:@order.txt".into());
        m.features.insert("order");
    }
    if r.chance(0.1) {
        a.push(format!("/includeoptional:{}", if r.chance(0.5) { "absent_too".into() } else { r.choice(&names) }));
    }
    let commons: Vec<String> = m.zeros.keys().filter(|n| !n.contains("lit")).cloned().collect();
    if !commons.is_empty() && r.chance(0.3) {
        directives.push(format!("/aligncomm:{},{}", r.choice(&commons), r.choice(&[0, 3, 6, 12])));
    }
    if r.chance(0.1) {
        let mut sections = vec![".text", ".rdata", ".data", ".mine", ".tls", ".pdata", ".absent"];
        r.shuffle(&mut sections);
        sections.truncate(r.int(1, 7));
        fs::write(c.dir.join("layout.txt"), sections.join("\n"))?;
        a.push("/sectionlayout:@layout.txt".into());
        m.features.insert("sectionlayout");
    }
    // With /force, LLD writes what is left of references to these.
    if r.chance(0.03) && !m.features.contains("missing") {
        m.features.insert("discard");
        a.push(format!("/discard-section:{}", r.choice(&[".mine", ".CRX", "plain", ".pdata", ".absent"])));
    }
    if m.features.contains("missing") {
        a.push(r.choice(&["/force:unresolved", "/force"]).into());
    }
    if r.chance(0.05) {
        directives.push("/merge:plain=.robin".into());
    }
    if r.chance(0.05) {
        directives.push("/section:.mine,rw".into());
    }
    Ok(())
}

/// A compiled resource file with a few entries.
fn resources(r: &mut Rng) -> Vec<u8> {
    let mut out = vec![0, 0, 0, 0, 0x20, 0, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0];
    out.resize(32, 0);
    let mut seen = std::collections::BTreeSet::new();
    for i in 0..r.int(1, 8) {
        let key = [r.below(5), r.below(6), r.below(3)];
        if !seen.insert(key) {
            continue;
        }
        let id = |n: usize, texts: &[&str]| -> Vec<u8> {
            match texts.get(n) {
                Some(text) => text.encode_utf16().chain([0]).flat_map(u16::to_le_bytes).collect(),
                None => [0xffff, 10 + n as u16].into_iter().flat_map(u16::to_le_bytes).collect(),
            }
        };
        let mut head = id(key[0], &["TYPE", "OTHER"]);
        head.extend(id(key[1], &["ALPHA", "BETA", "BET"]));
        while !head.len().is_multiple_of(4) {
            head.push(0);
        }
        head.extend_from_slice(&[0; 4]);
        head.extend_from_slice(&0x30u16.to_le_bytes());
        head.extend_from_slice(&[0x409u16, 0, 0x407][key[2]].to_le_bytes());
        head.extend_from_slice(&[0; 8]);
        let size = r.choice(&[0, 1, 5, 16, 333]);
        out.extend_from_slice(&(size as u32).to_le_bytes());
        out.extend_from_slice(&(8 + head.len() as u32).to_le_bytes());
        out.extend(head);
        out.extend(std::iter::repeat_n(i as u8 + 1, size));
        while !out.len().is_multiple_of(4) {
            out.push(0);
        }
    }
    out
}

fn tables(c: &Case<'_>, m: &mut Model, r: &mut Rng, a: &mut Vec<String>) -> Result<()> {
    for (i, library) in m.libraries.iter().enumerate() {
        let mut text = format!("LIBRARY {}\nEXPORTS\n", library.dll);
        for (name, ordinal, kind) in &library.exports {
            text.push_str(&format!("  {name}"));
            if *ordinal > 0 {
                text.push_str(&format!(" @{ordinal}"));
            }
            text.push_str(&format!(" {kind}\n"));
        }
        fs::write(c.dir.join(format!("import{i}.def")), text)?;
        let mut cmd = c.cmd(bald_test_support_lld::reference_lld_path(bald_test_support_lld::Flavor::LldLink));
        cmd.arg("/lib").args([
            format!("/def:import{i}.def"),
            format!("/out:import{i}.lib"),
            format!("/machine:{}", c.arch),
        ]);
        bald_test_support_fuzz::checked(&mut cmd, 60, false)?;
        a.push(format!("import{i}.lib"));
    }
    // Data cannot be loaded late.
    let late: Vec<String> = (m.libraries.iter())
        .filter(|l| l.exports.iter().all(|x| x.2 != "DATA") || r.chance(0.02))
        .map(|l| l.dll.clone())
        .collect();
    if !late.is_empty() && r.chance(0.5) {
        a.push(format!("/delayload:{}", r.choice(&late)));
        if r.chance(0.3) {
            a.push(r.choice(&["/delay:nobind", "/delay:unload"]).into());
        }
        let helper = if m.machine == Machine::X86 { "___delayLoadHelper2@8" } else { "__delayLoadHelper2" };
        let entry = &mut m.objects[0];
        let text = entry.section(".text", vec![0xc3; 8], crate::options_pe::model::CODE | 0x0050_0000, 0);
        entry.symbol(helper, 0, text, 2, None);
        m.features.insert("delayed");
    }
    if r.chance(0.2) {
        fs::write(c.dir.join("some.res"), resources(r))?;
        a.push("some.res".into());
        m.features.insert("resources");
    }
    if r.chance(0.15) {
        a.push(r.choice(&["/manifest", "/manifest:no", "/manifest:embed", "/manifest:embed,id=5"]).into());
    }
    if r.chance(0.1) {
        a.push(r.choice(&["/manifestuac:no", "/manifestuac:level='highestAvailable'"]).into());
    }
    if m.features.contains("guard") {
        a.push(format!("/guard:{}", r.choice(&["cf", "cf,nolongjmp", "cf,ehcont", "no", "ehcont"])));
    }
    if r.chance(0.1) {
        let mut stub = vec![0; r.choice(&[64, 100, 512, 5000])];
        stub[..2].copy_from_slice(b"MZ");
        fs::write(c.dir.join("stub.bin"), stub)?;
        a.push("/stub:stub.bin".into());
    }
    Ok(())
}

/// Write the objects, some of them in archives, and name them in some order.
fn inputs(c: &Case<'_>, m: &mut Model, r: &mut Rng, a: &mut Vec<String>) -> Result<()> {
    let mut files: Vec<File> = Vec::new();
    for (i, object) in m.objects.drain(..).enumerate() {
        match files.last_mut() {
            Some(file) if i > 1 && file.name.ends_with(".lib") && r.chance(0.6) => file.objects.push(object),
            _ if i > 0 && r.chance(0.3) => {
                files.push(File { name: format!("part{i}.lib"), objects: vec![object] });
            }
            _ => files.push(File { name: format!("o{i}.obj"), objects: vec![object] }),
        }
    }
    let mut names = Vec::new();
    let mut libraries = Vec::new();
    // LLD loads a member that is wanted already when it reads /start-lib, before
    // its next one, but the member of an archive after the files in its queue.
    let mut lazy: Vec<String> = Vec::new();
    for file in &files {
        if !file.name.ends_with(".lib") {
            fs::write(c.dir.join(&file.name), file.objects[0].bytes()?)?;
            names.push(file.name.clone());
            continue;
        }
        let mut members = Vec::new();
        for (i, object) in file.objects.iter().enumerate() {
            let member = format!("{}-{i}.obj", file.name.trim_end_matches(".lib"));
            fs::write(c.dir.join(&member), object.bytes()?)?;
            members.push(member);
        }
        m.features.insert("archives");
        match r.below(6) {
            0 if !m.features.contains("copies") => {
                lazy.push("/start-lib".into());
                lazy.extend(members);
                lazy.push("/end-lib".into());
            }
            1 => {
                c.archive(&file.name, &members, false)?;
                names.push(format!("/wholearchive:{}", file.name));
            }
            n => libraries.push(c.archive(&file.name, &members, n == 2)?),
        }
    }
    r.shuffle(&mut names);
    a.extend(names);
    a.extend(lazy);
    a.extend(libraries);
    Ok(())
}

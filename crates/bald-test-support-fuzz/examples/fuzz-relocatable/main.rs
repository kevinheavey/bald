//! Cross-link each reference and Bald partial through both final linkers.
mod generate;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, ensure_candidate, finding, semantic_sequential};
use generate::Inputs;
use regex_lite::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::LazyLock;

fn execute(cmd: &mut Command, candidate: bool) -> Result<String> {
    let output = checked(cmd.env("BALD_CACHE", "0").env("LC_ALL", "C"), 15, candidate)?;
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn symbols(listing: &str) -> BTreeMap<String, [String; 3]> {
    let mut map = BTreeMap::new();
    for row in listing.lines() {
        let f: Vec<_> = row.split_whitespace().collect();
        let n = f.len();
        if n < 8 || !f[0].ends_with(':') || f[3] == "SECTION" {
            continue;
        }
        // GNU readelf spells the same binding differently under EI_OSABI=SYSV.
        let mut bind = f[4..n - 3].join(" ");
        if bind == "<OS specific>: 10" {
            bind = "UNIQUE".into();
        }
        map.insert(f[n - 1].to_owned(), [f[3].to_owned(), bind, f[n - 3].to_owned()]);
    }
    map
}

fn sections(listing: &str) -> BTreeMap<String, [String; 4]> {
    static SECTION: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^\s*\[\s*\d+\]\s+(\.\S*)\s+(\S+)\s+[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+(\S*)\s+\d+\s+\d+\s+(\d+)").unwrap()
    });
    let mut map = BTreeMap::new();
    for row in listing.lines() {
        let Some(m) = SECTION.captures(row) else { continue };
        // Empty synthetic sections can be dropped by different producers.
        if matches!(&m[1], ".llvm_addrsig" | ".branch_lt") {
            continue;
        }
        map.insert(m[1].into(), [m[2].into(), m[3].into(), m[4].into(), m[5].into()]);
    }
    map
}

fn relocations(listing: &str) -> BTreeMap<String, BTreeMap<String, usize>> {
    let mut map = BTreeMap::<String, BTreeMap<String, usize>>::new();
    let mut table = None;
    for row in listing.lines() {
        if let Some((name, _)) = row.strip_prefix("Relocation section '").and_then(|s| s.split_once('\'')) {
            table = Some(map.entry(name.into()).or_default());
        } else if let Some(entries) = table.as_mut()
            && let Some(kind) = row.split_whitespace().nth(2)
            && kind.starts_with("R_")
            && !kind.ends_with("_NONE")
        {
            *entries.entry(kind.into()).or_default() += 1;
        }
    }
    map
}

fn compare<T: PartialEq + std::fmt::Debug>(
    kind: &str,
    reference: BTreeMap<String, T>,
    actual: BTreeMap<String, T>,
    allow_extra: bool,
) -> Result<()> {
    for name in reference.keys().chain(actual.keys().filter(|_| !allow_extra)) {
        if reference.get(name) != actual.get(name) {
            return Err(finding(format!(
                "{kind} {name} differs: reference {:?}, Bald {:?}",
                reference.get(name),
                actual.get(name)
            )));
        }
    }
    Ok(())
}

struct Partial {
    candidate: bool,
    name: &'static str,
    object: String,
    driver: Vec<String>,
}

impl Partial {
    fn build(c: &Case, inputs: &Inputs, candidate: bool) -> Result<Self> {
        let name = if candidate { "bald" } else { "gnu" };
        let object = format!("partial.{name}.o");
        let mut driver = c.driver(candidate)?;
        if candidate {
            driver.push("-Wl,--no-fork".into());
        }
        execute(c.cmd(c.target.cxx()).args(["-r", "-o", &object]).args(&inputs.objects).args(&driver), candidate)?;
        let partial = Self { candidate, name, object, driver };
        if !partial.readelf(c, "-hW")?.contains("REL (Relocatable file)") {
            ensure_candidate(!candidate, "Bald partial is not ET_REL")?;
            anyhow::bail!("reference partial is not ET_REL");
        }
        partial.readelf(c, "-SWrgs")?;
        Ok(partial)
    }

    fn readelf(&self, c: &Case, option: &str) -> Result<String> {
        execute(c.cmd(c.target.tool("readelf")).args([option, &self.object]), self.candidate)
    }

    fn finish(&self, c: &Case, consumer: &Self, expected: &str) -> Result<()> {
        let name = format!("final.{}.{}", self.name, consumer.name);
        let candidate = self.candidate || consumer.candidate;
        execute(
            c.cmd(c.target.cxx()).args(["-no-pie", "-o", &name, "main.cpp.o", &self.object]).args(&consumer.driver),
            candidate,
        )?;
        let actual = execute(&mut c.program(&name), candidate)?;
        if candidate {
            ensure_candidate(actual == expected, format!("{name} produced {actual:?}, expected {expected:?}"))?;
        } else {
            ensure!(actual == expected, "reference produced {actual:?}, expected {expected:?}");
        }
        Ok(())
    }

    fn survivors(&self, c: &Case, reference: &Self, inputs: &Inputs) -> Result<BTreeSet<String>> {
        let name = format!("gc.{}", self.name);
        execute(
            c.cmd(c.target.cxx())
                .args(["-no-pie", "-Wl,--gc-sections", "-o", &name, "main.cpp.o", &self.object])
                .args(&reference.driver),
            self.candidate,
        )?;
        execute(&mut c.program(&name), self.candidate)?;
        let listing = execute(c.cmd(c.target.tool("nm")).arg(name), self.candidate)?;
        Ok(listing
            .lines()
            .filter_map(|line| line.split_whitespace().next_back())
            .filter(|symbol| inputs.dead.contains(*symbol))
            .map(str::to_owned)
            .collect())
    }
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let inputs = generate::generate(c, rng)?;
    // Establish that the generated case works on the reference alone first.
    let reference = Partial::build(c, &inputs, false)?;
    reference.finish(c, &reference, &inputs.expected)?;
    let bald = Partial::build(c, &inputs, true)?;
    for (producer, consumer) in [(&bald, &reference), (&reference, &bald), (&bald, &bald)] {
        producer.finish(c, consumer, &inputs.expected)?;
    }
    compare("section", sections(&reference.readelf(c, "-SW")?), sections(&bald.readelf(c, "-SW")?), false)?;
    compare("relocations", relocations(&reference.readelf(c, "-rW")?), relocations(&bald.readelf(c, "-rW")?), false)?;
    compare("symbol", symbols(&reference.readelf(c, "-sW")?), symbols(&bald.readelf(c, "-sW")?), true)?;
    // With one consumer, any GC difference reflects the producer's granularity.
    let expected = reference.survivors(c, &reference, &inputs)?;
    let actual = bald.survivors(c, &reference, &inputs)?;
    ensure_candidate(expected == actual, format!("GC kept {actual:?} via Bald, {expected:?} via reference"))
}

fn main() {
    let mut finals = 0;
    semantic_sequential("relocatable", &["g++", "readelf", "nm"], |c, rng| {
        case(c, rng)?;
        finals += 6;
        Ok(())
    });
    if finals > 0 {
        println!("{finals} cross-linked executables");
    }
}

#[test]
fn readelf_metadata() {
    assert_eq!(
        symbols(" 4: 00 4 OBJECT <OS specific>: 10 DEFAULT 1 foo"),
        symbols(" 4: 00 4 OBJECT UNIQUE DEFAULT 1 foo\n5: 00 0 SECTION LOCAL DEFAULT 1 .text")
    );
    let listing = " [ 9] .text.ax PROGBITS 00 40 01 00 AX 0 0 16\n [10] .debug_x PROGBITS 00 41 02 00    0 0 1";
    let shape = sections(listing);
    assert_eq!(shape[".text.ax"], ["PROGBITS", "00", "AX", "16"]);
    assert_eq!(shape[".debug_x"], ["PROGBITS", "00", "", "1"]);
    let counts = relocations("Relocation section '.rela.text' at offset 1\n00 00 R_X86_64_NONE\n00 00 R_X86_64_PC32");
    assert_eq!(counts[".rela.text"], BTreeMap::from([("R_X86_64_PC32".into(), 1)]));
}

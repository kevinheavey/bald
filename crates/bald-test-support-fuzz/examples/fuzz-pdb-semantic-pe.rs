//! Compare what a debugger reads from Bald's PDB with the pinned lld-link's,
//! whatever the layout: each procedure's size and the source line of every
//! byte it covers, each data symbol's bytes, and that every global name
//! resolves through the globals hash. Programs mix objects with full,
//! line-only and no debug information, so COMDAT copies (inline functions'
//! statics, selectany data, templates) are kept from objects that do not
//! describe them, and links fold and collect with /OPT:ICF and /OPT:REF.
pub mod pe_shared;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Rng, checked};
use pe_shared::{Case, ENTRY, Outcome, pick_units};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Compile flags per unit: full, line-only and no debug information.
const FLAVORS: &[&[&str]] = &[
    &["-O0", "-g", "-gcodeview"],
    &["-O2", "-g", "-gcodeview"],
    &["-O1", "-gline-tables-only", "-gcodeview"],
    &["-O2"],
];
const CXX: &[&str] = &["-fno-exceptions", "-fno-rtti", "-fno-stack-protector", "-mno-stack-arg-probe"];
/// Symbolized addresses per case, so one case stays quick.
const MAX_ADDRESSES: usize = 6000;

fn header(shared: usize) -> String {
    let mut h = String::from("#pragma once\n");
    for k in 0..shared {
        let v = 100 + k;
        let _ = write!(
            h,
            "inline int &counter_{k}() {{ static int c = {v}; return ++c, c; }}\n\
             __declspec(selectany) int sel_{k} = {};\n\
             struct Pair_{k} {{ int a; short b; unsigned char bits : 3; }};\n\
             template <int N> struct Box_{k} {{ int v[N]; int get() const {{ return v[0] + N + {k}; }} }};\n\
             template <int N> int tpl_{k}(int x) {{ Box_{k}<N> b{{{{x}}}}; return b.get(); }}\n\
             inline int same_{k}(int x) {{ return x * 3 + 1; }}\n",
            200 + k
        );
    }
    h
}

fn unit(i: usize, shared: usize, r: &mut Rng) -> String {
    let mut s = format!("#include \"shared.h\"\nstatic int local_{i} = {};\nint glob_{i} = {};\n", 300 + i, 400 + i);
    let _ = writeln!(s, "namespace {{ struct Hidden_{i} {{ int x; long long y; }}; }}");
    let _ = writeln!(s, "static int helper_{i}(int x) {{ Hidden_{i} h{{x, 2}}; return h.x + (int)h.y + local_{i}; }}");
    let _ = writeln!(s, "int fold_{i}(int x) {{ return x * 5 + 2; }}");
    let mut body = format!("helper_{i}(x) + glob_{i} + fold_{i}(x)");
    let picked = r.int(1, shared);
    for k in r.sample(&(0..shared).collect::<Vec<_>>(), picked) {
        let n = r.int(1, 3);
        let _ = write!(body, " + counter_{k}() + sel_{k} + tpl_{k}<{n}>(x) + same_{k}(x)");
        if r.chance(0.5) {
            let _ = write!(body, " + (int)sizeof(Pair_{k})");
        }
    }
    let _ = writeln!(s, "extern \"C\" int unit_{i}(int x) {{ return {body}; }}");
    s
}

type Procs = BTreeMap<(String, String), Vec<(u16, u64, u64)>>;
type Datas = BTreeMap<String, BTreeSet<(u16, u64)>>;
/// The image base, and each section's RVA, raw size and file offset.
type Layout = (u64, Vec<(u64, u64, u64)>);

/// Procedures by (module file name, name) and data symbols by name, as
/// `llvm-pdbutil` dumps them: `(section, offset[, code size])`.
fn records(c: &Case<'_>, pdb: &str) -> Result<(Procs, Datas)> {
    let dump = checked(c.cmd("llvm-pdbutil").args(["dump", "--symbols", "--globals", pdb]), 60, false)?;
    let text = String::from_utf8(dump.stdout)?;
    let module = regex_lite::Regex::new(r"^\s*Mod \d+ \| `(.*)`:$")?;
    let record =
        regex_lite::Regex::new(r"S_(GPROC32|LPROC32|GDATA32|LDATA32|GTHREAD32|LTHREAD32)\S* \[size = \d+\] `(.*)`$")?;
    let address = regex_lite::Regex::new(r"addr = (\d+):(\d+)(?:, code size = (\d+))?")?;
    let (mut procs, mut datas) = (Procs::new(), Datas::new());
    let mut current = String::new();
    let lines: Vec<&str> = text.lines().collect();
    for (at, line) in lines.iter().enumerate() {
        if let Some(m) = module.captures(line) {
            current = m[1].rsplit(['/', '\\']).next().unwrap_or_default().to_owned();
        } else if let Some(m) = record.captures(line) {
            let next = lines.get(at + 1).copied().unwrap_or_default();
            let a = address.captures(next).with_context(|| format!("no address after {line}"))?;
            let place = (a[1].parse::<u16>()?, a[2].parse::<u64>()?);
            if m[1].contains("PROC") {
                let size = a.get(3).context("procedure without a code size")?.as_str().parse()?;
                procs.entry((current.clone(), m[2].to_owned())).or_default().push((place.0, place.1, size));
            } else if place.0 != 0 {
                // lld-link describes data /OPT:REF removed at 0000:0000; Bald omits it.
                datas.entry(m[2].to_owned()).or_default().insert(place);
            }
        }
    }
    Ok((procs, datas))
}

fn layout(c: &Case<'_>, image: &str) -> Result<Layout> {
    let out = checked(c.cmd("llvm-readobj").args(["--file-headers", "--sections", image]), 30, false)?;
    let text = String::from_utf8(out.stdout)?;
    let hex = |key: &str, line: &str| {
        line.trim().strip_prefix(key).map(|v| u64::from_str_radix(v.trim().trim_start_matches("0x"), 16))
    };
    let mut base = None;
    let mut sections = Vec::new();
    let mut rva = 0;
    let mut raw = 0;
    for line in text.lines() {
        if base.is_none()
            && let Some(v) = hex("ImageBase:", line)
        {
            base = Some(v?);
        } else if let Some(v) = hex("VirtualAddress:", line) {
            rva = v?;
        } else if let Some(v) = line.trim().strip_prefix("RawDataSize:") {
            raw = v.trim().parse()?;
        } else if let Some(v) = hex("PointerToRawData:", line) {
            sections.push((rva, raw, v?));
        }
    }
    Ok((base.context("no image base")?, sections))
}

/// `llvm-symbolizer` output per address, with the image's name removed.
fn symbolize(c: &Case<'_>, image: &str, addresses: &[u64]) -> Result<Vec<String>> {
    let input: String = addresses.iter().map(|a| format!("{a:#x}\n")).collect();
    std::fs::write(c.dir.join(format!("{image}.addresses")), input)?;
    let out = checked(
        c.cmd("llvm-symbolizer")
            .arg(format!("--obj={image}"))
            .args(["--inlining", "--functions=linkage", "--relative-address"])
            .stdin(std::fs::File::open(c.dir.join(format!("{image}.addresses")))?),
        120,
        false,
    )?;
    let text = String::from_utf8(out.stdout)?.replace(image, "IMAGE");
    let blocks: Vec<String> = text.trim_end().split("\n\n").map(str::to_owned).collect();
    ensure!(
        blocks.len() == addresses.len(),
        "llvm-symbolizer answered {} of {} addresses",
        blocks.len(),
        addresses.len()
    );
    Ok(blocks)
}

/// The globals a lookup by name does not find.
fn unreachable_globals(c: &Case<'_>, pdb: &str) -> Result<Vec<String>> {
    let list = |args: &[String]| -> Result<BTreeSet<String>> {
        let out = checked(c.cmd("llvm-pdbutil").args(["dump", "--globals"]).args(args).arg(pdb), 60, false)?;
        let names = regex_lite::Regex::new(r"\] `(.*)`$")?;
        Ok(String::from_utf8(out.stdout)?.lines().filter_map(|l| names.captures(l).map(|m| m[1].to_owned())).collect())
    };
    let all = list(&[])?;
    let found = list(&all.iter().map(|name| format!("--global-name={name}")).collect::<Vec<_>>())?;
    Ok(all.difference(&found).cloned().collect())
}

struct Image {
    name: &'static str,
    layout: Layout,
    bytes: Vec<u8>,
    procs: Procs,
    datas: Datas,
}

impl Image {
    fn read(c: &Case<'_>, name: &'static str, pdb: &str) -> Result<Self> {
        let (procs, datas) = records(c, pdb)?;
        Ok(Self { name, layout: layout(c, name)?, bytes: std::fs::read(c.dir.join(name))?, procs, datas })
    }
    fn rva(&self, (section, offset): (u16, u64)) -> Result<u64> {
        let s = self.layout.1.get(usize::from(section).wrapping_sub(1)).context("section out of range")?;
        Ok(s.0 + offset)
    }
    fn word(&self, (section, offset): (u16, u64)) -> Option<[u8; 4]> {
        let &(_, raw, file) = self.layout.1.get(usize::from(section).wrapping_sub(1))?;
        let at = usize::try_from(file + offset).ok()?;
        (offset + 4 <= raw).then(|| self.bytes.get(at..at + 4)?.try_into().ok()).flatten()
    }
}

fn compare(c: &Case<'_>, reference: &Image, candidate: &Image) -> Result<()> {
    let keys = |image: &Image| image.procs.keys().cloned().collect::<BTreeSet<_>>();
    let (ref_keys, cand_keys) = (keys(reference), keys(candidate));
    ensure!(
        ref_keys == cand_keys,
        "procedures differ: only reference {:?}, only Bald {:?}",
        ref_keys.difference(&cand_keys).collect::<Vec<_>>(),
        cand_keys.difference(&ref_keys).collect::<Vec<_>>()
    );
    let mut pairs = Vec::new();
    for (key, ref_procs) in &reference.procs {
        let mut a = ref_procs.clone();
        let mut b = candidate.procs[key].clone();
        a.sort_by_key(|p| p.2);
        b.sort_by_key(|p| p.2);
        ensure!(a.iter().map(|p| p.2).eq(b.iter().map(|p| p.2)), "{key:?}: code sizes {a:?} against {b:?}");
        pairs.extend(a.into_iter().zip(b).map(|(x, y)| (key.clone(), x, y)));
    }
    let (mut ref_addresses, mut cand_addresses, mut owners) = (Vec::new(), Vec::new(), Vec::new());
    'all: for (key, x, y) in &pairs {
        for i in 0..x.2 {
            if ref_addresses.len() == MAX_ADDRESSES {
                break 'all;
            }
            ref_addresses.push(reference.rva((x.0, x.1))? + i);
            cand_addresses.push(candidate.rva((y.0, y.1))? + i);
            owners.push((key, i));
        }
    }
    let ref_lines = symbolize(c, reference.name, &ref_addresses)?;
    let cand_lines = symbolize(c, candidate.name, &cand_addresses)?;
    if let Some(at) = (0..owners.len()).find(|&i| ref_lines[i] != cand_lines[i]) {
        let (key, offset) = owners[at];
        anyhow::bail!("{key:?}+{offset}: reference reads\n{}\nBald reads\n{}", ref_lines[at], cand_lines[at]);
    }
    let names = |image: &Image| image.datas.keys().cloned().collect::<BTreeSet<_>>();
    let (ref_names, cand_names) = (names(reference), names(candidate));
    ensure!(
        ref_names == cand_names,
        "data symbols differ: only reference {:?}, only Bald {:?}",
        ref_names.difference(&cand_names).collect::<Vec<_>>(),
        cand_names.difference(&ref_names).collect::<Vec<_>>()
    );
    for (name, places) in &reference.datas {
        let words = |image: &Image, places: &BTreeSet<(u16, u64)>| -> BTreeSet<Option<[u8; 4]>> {
            places.iter().map(|&p| image.word(p)).collect()
        };
        let (a, b) = (words(reference, places), words(candidate, &candidate.datas[name]));
        ensure!(a == b, "data `{name}` reads {a:?} in the reference, {b:?} in Bald");
    }
    let missing = unreachable_globals(c, "bald.pdb")?;
    ensure!(missing.is_empty(), "globals not found through the hash: {missing:?}");
    Ok(())
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let count = r.int(2, 5);
    let shared = r.int(1, 3);
    std::fs::write(c.dir.join("shared.h"), header(shared))?;
    let mut flavors = Vec::new();
    for i in 0..count {
        let flavor = r.choice(FLAVORS);
        c.compile(&format!("unit-{i}"), "cc", &unit(i, shared, r), &[flavor, CXX].concat())?;
        flavors.push(flavor.join(" "));
    }
    let (direct, archived) = pick_units(count, r);
    let mut entry = ENTRY.to_owned();
    for i in 0..count {
        let _ = writeln!(entry, "int unit_{i}(int);");
    }
    entry.push_str("void mainCRTStartup(void) { int sum = 0;\n");
    for i in 0..count {
        let _ = writeln!(entry, "sum += unit_{i}({i});");
    }
    entry.push_str("ExitProcess((unsigned)sum); }\n");
    let mut args = vec![c.compile("entry", "c", &entry, &["-O1", "-g", "-gcodeview", "-fno-stack-protector"])?];
    args.extend(direct.iter().map(|i| format!("unit-{i}.obj")));
    if !archived.is_empty() {
        let members: Vec<_> = archived.iter().map(|i| format!("unit-{i}.obj")).collect();
        args.push(c.archive("units.lib", &members, false)?);
    }
    args.push(c.kernel(&["ExitProcess"])?);
    let opt = r.choice(&["/opt:noref", "/opt:ref,noicf", "/opt:ref,icf", "/opt:noref,icf"]);
    out.mode = opt;
    c.manifest(serde_json::json!({"arch": c.arch, "count": count, "shared": shared, "flavors": flavors,
        "archived": archived, "opt": opt, "arguments": args}))?;
    for (candidate, image, pdb) in [(false, "ref.exe", "ref.pdb"), (true, "bald.exe", "bald.pdb")] {
        out.candidate = candidate;
        let mut cmd = c.link_cmd(candidate);
        cmd.arg(format!("/machine:{}", c.arch))
            .args(["/nodefaultlib", "/subsystem:console", "/entry:mainCRTStartup", "/debug", "/incremental:no", opt])
            .arg(format!("/out:{image}"))
            .arg(format!("/pdb:{pdb}"))
            .args(&args);
        checked(&mut cmd, 120, candidate)?;
        c.audit(image)?;
    }
    out.candidate = false;
    let reference = Image::read(c, "ref.exe", "ref.pdb")?;
    out.candidate = true;
    let candidate = Image::read(c, "bald.exe", "bald.pdb")?;
    out.measured = reference.datas.len();
    compare(c, &reference, &candidate)
}

fn main() -> std::process::ExitCode {
    pe_shared::launch("pdb-semantic-pe", exercise)
}

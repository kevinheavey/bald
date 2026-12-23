//! Compare symbol-normalized C++ exception tables before and after GC and ICF.
pub mod pe_shared;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Rng, checked, root};
use pe_shared::{Case, Outcome, X64};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::process::{Command, ExitCode};

const TYPES: [&str; 3] = ["Alpha", "Beta", "Gamma"];
const HEADER: &str = "struct Alpha { int tag; };\nstruct Beta { int tag; };\nstruct Gamma { int tag; };\n";

fn compile(c: &Case<'_>, stem: &str, source: &str) -> Result<String> {
    c.compile(
        stem,
        "cc",
        source,
        &["-O1", "-fexceptions", "-fcxx-exceptions", "-ffunction-sections", "-fdata-sections"],
    )
}

fn generate(c: &Case<'_>, r: &mut Rng) -> Result<(Vec<String>, u32)> {
    let depth = r.int(2, 5);
    let thrown = r.choice(&TYPES);
    let mut catches = vec![];
    let mut frames = vec![];
    for index in 0..depth {
        let other = r.choice(&TYPES);
        let caught = if index + 1 == depth {
            r.choice(&[None, Some(other)])
        } else {
            r.choice(&[None, Some(thrown), Some(other)])
        };
        catches.push(caught);
        frames.push(json!({"index":index,"catches":caught,"throws":thrown}));
    }
    let winner = catches.iter().rposition(|&x| x == Some(thrown));
    let expected = winner.map_or(200, |i| i as u32 + 1);
    let mut twins = vec![];
    let mut inputs = vec![];
    let mut entry = String::from(HEADER) + "int frame_0(void);\n";
    for (i, caught) in catches.iter().enumerate() {
        let mut s = HEADER.to_string();
        let next = i + 1;
        let body = if next < depth {
            s.push_str(&format!("int frame_{next}(void);\n"));
            format!("return frame_{next}();")
        } else {
            format!("throw {thrown}{{{i}}};")
        };
        s.push_str("extern \"C\" int quiet(int);\n");
        let body = if let Some(name) = caught {
            format!("try {{ {body} }} catch (const {name} &) {{ return {i} + 1; }}")
        } else {
            body
        };
        s.push_str(&format!("int frame_{i}(void) {{ {body} }}\n"));
        if r.chance(0.6) {
            for side in ["a", "b"] {
                let twin = format!("twin_{i}_{side}");
                s.push_str(&format!(
                    "int {twin}(void) {{ try {{ return quiet({i}); }} catch (const Alpha &) {{ return 7; }} }}\n"
                ));
                entry.push_str(&format!("int {twin}(void);\n"));
                twins.push(twin);
            }
        }
        inputs.push(compile(c, &format!("f{i}"), &s)?);
    }
    entry.push_str("extern \"C\" int quiet(int value) { return value; }\n");
    let calls = if twins.is_empty() {
        "0".into()
    } else {
        twins.iter().map(|t| format!("{t}()")).collect::<Vec<_>>().join(" + ")
    };
    let chain = format!(
        "int caught; try {{ caught = frame_0(); }} catch (...) {{ caught = 200; }} volatile int twins = {calls}; (void)twins;"
    );
    if c.native {
        entry.push_str(&format!("int main(void) {{ {chain} return caught; }}\n"));
    } else {
        entry.push_str(&format!(
            "extern \"C\" {}extern \"C\" void mainCRTStartup(void) {{ {chain} ExitProcess(caught); }}\n",
            pe_shared::ENTRY
        ));
    }
    inputs.push(compile(c, "main", &entry)?);
    if !c.native {
        let mut runtime = ".text\n".to_string();
        let ret = if c.arch == X64 { "retq" } else { "ret" };
        for symbol in ["__CxxFrameHandler3", "_CxxThrowException", "ExitProcess"] {
            runtime.push_str(&format!(".globl {symbol}\n{symbol}: {ret}\n"));
        }
        runtime.push_str(".data\n.globl \"??_7type_info@@6B@\"\n\"??_7type_info@@6B@\": .quad 0\n");
        inputs.push(c.asm("runtime", &runtime)?);
    }
    c.manifest(json!({"arch":c.arch,"frames":frames,"thrown":thrown,"winner":winner,"expected":expected,"twins":twins,"inputs":inputs}))?;
    Ok((inputs, expected))
}

type Symbols = BTreeMap<String, Vec<u64>>;

fn listing(c: &Case<'_>, files: &[String]) -> Result<Symbols> {
    let output = checked(c.cmd("llvm-nm").arg("--defined-only").args(files), 30, false)?;
    let mut symbols = Symbols::new();
    for line in std::str::from_utf8(&output.stdout)?.lines() {
        let mut fields = line.split_whitespace();
        if let (Some(address), Some(_kind), Some(name)) = (fields.next(), fields.next(), fields.next()) {
            symbols.entry(name.to_string()).or_default().push(u64::from_str_radix(address, 16)?);
        }
    }
    Ok(symbols)
}

fn bytes<const N: usize>(data: &[u8], offset: usize) -> Result<[u8; N]> {
    Ok(data.get(offset..offset + N).context("short PE image")?.try_into()?)
}
fn word(data: &[u8], offset: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(bytes(data, offset)?))
}

struct Tables<'a> {
    data: &'a [u8],
    sections: Vec<(u32, usize, usize)>,
    names: BTreeMap<u32, String>,
    pdata: u32,
    size: u32,
    x64: bool,
}

impl<'a> Tables<'a> {
    fn new(data: &'a [u8], listing: &Symbols, other: &Symbols) -> Result<Self> {
        let pe = word(data, 60)? as usize;
        ensure!(bytes::<4>(data, pe)? == *b"PE\0\0", "missing PE signature");
        let x64 = u16::from_le_bytes(bytes(data, pe + 4)?) == 0x8664;
        let opt = pe + 24;
        let base = u64::from_le_bytes(bytes(data, opt + 24)?);
        let mut names: BTreeMap<u32, String> = BTreeMap::new();
        for (name, addresses) in listing {
            if !other.contains_key(name) {
                continue;
            }
            for address in addresses {
                if let Some(rva) = address.checked_sub(base).and_then(|x| u32::try_from(x).ok()) {
                    let group = names.entry(rva).or_default();
                    if !group.is_empty() {
                        group.push('/');
                    }
                    group.push_str(name);
                }
            }
        }
        let start = opt + usize::from(u16::from_le_bytes(bytes(data, pe + 20)?));
        let mut sections = vec![];
        for i in 0..usize::from(u16::from_le_bytes(bytes(data, pe + 6)?)) {
            let at = start + 40 * i;
            sections.push((word(data, at + 12)?, word(data, at + 20)? as usize, word(data, at + 16)? as usize));
        }
        // PE32+ data directory 3, IMAGE_DIRECTORY_ENTRY_EXCEPTION.
        let directory = opt + 112 + 3 * 8;
        Ok(Self { data, sections, names, pdata: word(data, directory)?, size: word(data, directory + 4)?, x64 })
    }
    fn symbol(&self, rva: u32) -> String {
        if rva == 0 {
            return "0".into();
        }
        match self.names.range(..=rva).next_back() {
            Some((&start, names)) if start == rva => names.clone(),
            Some((&start, names)) => format!("{names}+{:#x}", rva - start),
            None => format!("?{rva:#x}"),
        }
    }
    fn read(&self, rva: u32, len: u32) -> Result<&[u8]> {
        for &(start, raw, size) in &self.sections {
            if let Some(offset) = rva.checked_sub(start) {
                let end = offset as usize + len as usize;
                if end <= size {
                    return self.data.get(raw + offset as usize..raw + end).context("short PE section");
                }
            }
        }
        anyhow::bail!("{rva:#x} is not in a section")
    }
    fn words<const N: usize>(&self, rva: u32) -> Result<[u32; N]> {
        let data = self.read(rva, N as u32 * 4)?;
        let mut result = [0; N];
        for (i, x) in result.iter_mut().enumerate() {
            *x = word(data, 4 * i)?;
        }
        Ok(result)
    }

    fn func_info(&self, rva: u32) -> Result<Value> {
        let [magic, states, unwind, tries, try_map, entries, ip_map, unwind_help, es_types, flags] = self.words(rva)?;
        let mut unwind_map = vec![];
        for i in 0..states {
            let [to, action] = self.words(unwind + 8 * i)?;
            unwind_map.push((to as i32, self.symbol(action)));
        }
        let mut try_blocks = vec![];
        for i in 0..tries {
            let [low, high, catch_high, catches, map] = self.words(try_map + 20 * i)?;
            let mut handlers = vec![];
            for j in 0..catches {
                let [attributes, descriptor, object, handler, frame] = self.words(map + 20 * j)?;
                handlers.push((attributes, self.symbol(descriptor), object, self.symbol(handler), frame));
            }
            try_blocks.push(json!({"low":low,"high":high,"catch_high":catch_high,"handlers":handlers}));
        }
        let mut ip_to_state = vec![];
        for i in 0..entries {
            let [ip, state] = self.words(ip_map + 8 * i)?;
            ip_to_state.push((self.symbol(ip), state as i32));
        }
        Ok(
            json!({"magic":magic,"states":states,"unwind_help":unwind_help,"es_types":es_types,"flags":flags,"unwind_map":unwind_map,"try_blocks":try_blocks,"ip_to_state":ip_to_state}),
        )
    }

    fn handler(&self, at: u32, info: &mut Value) -> Result<()> {
        let [handler, data] = self.words(at)?;
        let name = self.symbol(handler);
        if name.starts_with("__CxxFrameHandler3") {
            info["func_info"] = self.func_info(data)?;
        }
        info["handler"] = Value::String(name);
        Ok(())
    }

    fn x64_unwind(&self, rva: u32, depth: u32) -> Result<Value> {
        ensure!(depth < 64, "excessive unwind chain");
        let header = self.read(rva, 4)?;
        let flags = header[0] >> 3;
        let codes = u32::from(header[2]);
        let mut info = json!({"header":self.read(rva,4+2*codes)?});
        let at = rva + 4 + 2 * (codes + (codes & 1));
        if flags & 4 != 0 {
            let [begin, end, next] = self.words(at)?;
            info["chained"] = json!([self.symbol(begin), self.symbol(end), self.x64_unwind(next, depth + 1)?]);
        } else if flags & 3 != 0 {
            self.handler(at, &mut info)?;
        }
        Ok(info)
    }
    fn arm64_unwind(&self, rva: u32) -> Result<Value> {
        let [first] = self.words(rva)?;
        let mut epilogs = (first >> 22) & 31;
        let mut words = first >> 27;
        let mut at = rva + 4;
        if epilogs == 0 && words == 0 {
            let [ext] = self.words(at)?;
            epilogs = ext & 0xffff;
            words = (ext >> 16) & 255;
            at += 4;
        }
        if first & (1 << 21) == 0 {
            at += 4 * epilogs;
        }
        at += 4 * words;
        let mut info = json!({"header":self.read(rva,at-rva)?});
        if first & (1 << 20) != 0 {
            self.handler(at, &mut info)?;
        }
        Ok(info)
    }
    fn entries(&self) -> Result<BTreeMap<String, Value>> {
        let mut entries = BTreeMap::new();
        if self.x64 {
            for i in 0..self.size / 12 {
                let [begin, end, unwind] = self.words(self.pdata + 12 * i)?;
                let mut info = self.x64_unwind(unwind, 0)?;
                info["length"] = json!(end.checked_sub(begin).context("negative function size")?);
                entries.insert(self.symbol(begin), info);
            }
        } else {
            for i in 0..self.size / 8 {
                let [begin, word] = self.words(self.pdata + 8 * i)?;
                let info = if word & 3 != 0 { json!({"packed":word}) } else { self.arm64_unwind(word)? };
                entries.insert(self.symbol(begin), info);
            }
        }
        Ok(entries)
    }
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let (inputs, expected) = generate(c, r)?;
    let own = listing(c, &inputs)?;
    let runtime: &[&str] = if c.native {
        &["/defaultlib:libcmt", "/defaultlib:libvcruntime", "/defaultlib:libucrt", "/defaultlib:kernel32"]
    } else {
        &["/nodefaultlib", "/entry:mainCRTStartup"]
    };
    for (variant, gc, icf) in
        [("plain", "/opt:noref", "/opt:noicf"), ("gc", "/opt:ref", "/opt:noicf"), ("icf", "/opt:ref", "/opt:icf")]
    {
        let mut images = vec![];
        for (label, candidate) in [("lld", false), ("bald", true)] {
            out.candidate = candidate;
            let image = format!("{label}-{variant}.exe");
            checked(
                c.link_cmd(candidate)
                    .arg(format!("/machine:{}", c.arch))
                    .args(["/subsystem:console", "/debug:symtab", "/incremental:no"])
                    .args(runtime)
                    .args([gc, icf])
                    .arg(format!("/out:{image}"))
                    .args(&inputs),
                60,
                candidate,
            )?;
            c.audit(&image)?;
            let path = c.dir.join(&image);
            checked(
                Command::new("uv")
                    .args(["run", "--managed-python", "--script"])
                    .arg(root().join("scripts/verify-output.py"))
                    .arg(&path)
                    .env_remove("BALD_VERIFY_SKIP"),
                60,
                false,
            )?;
            if c.native {
                let (code, _) = c.execute(&image)?;
                ensure!(code == expected, "{image} exited {code}, expected {expected}");
            }
            images.push((fs::read(path)?, listing(c, &[image])?));
        }
        let parse = |i: usize| Tables::new(&images[i].0, &images[i].1, &images[1 - i].1)?.entries();
        out.candidate = false;
        let reference = parse(0)?;
        out.candidate = true;
        let actual = parse(1)?;
        // The MSVC runtime may select different copies of duplicate archive symbols.
        for name in reference.keys().chain(actual.keys()).collect::<BTreeSet<_>>() {
            if name.split('+').next().unwrap().split('/').any(|n| own.contains_key(n)) {
                ensure!(
                    reference.get(name) == actual.get(name),
                    "{variant} exception data for {name}: lld-link {:?}, bald {:?}",
                    reference.get(name),
                    actual.get(name)
                );
            }
        }
    }
    Ok(())
}
fn main() -> ExitCode {
    pe_shared::launch("unwind-semantic-pe", exercise)
}

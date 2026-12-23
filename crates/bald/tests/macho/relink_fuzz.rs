//! Patches without `--incremental` must write the scratch link's bytes. An
//! `--incremental` patch re-places atoms, so it is compared symbolically. The
//! long mode is in `scripts/README.md`.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_verdict::Verdict;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_macho::image::{
    LC_DYLD_CHAINED_FIXUPS, MachoSection, Symbol, load_commands, macho_sections, symbol_table,
};
use bald_test_support_macho::macho::{can_execute_macho, have_tools, objdump, sdk_path};
use bald_test_support_relink::exec::checked;
use bald_test_support_relink::session::{Format, LinkRun, Same, Spec, bytes_equal, fuzz, scenario};
use bald_test_support_relink_dialect::{DEFAULT_ONLY, Dialect, HIDDEN_VISIBILITIES};
use bald_test_support_relink_program::edits::Edit;
use bald_test_support_relink_program::program::Kind;

const MAIN: &str = "int printf(const char *, ...);\n\
    int main(void) { printf(\"%08x\\n\", fuzz_check()); return 0; }\n";

const FLAGS: &[&str] = &["--incremental", "-dead_strip", "-platform_version macos 14.0 14.0", "-export_dynamic"];

/// For programs that link `--incremental` unless this says otherwise: the
/// patches that move code need most of the attention.
const PATCHED_FLAGS: &[&str] = &[
    "--no-incremental",
    "-dead_strip",
    "-platform_version macos 14.0 14.0",
    "-export_dynamic",
    "-adhoc_codesign",
    "-no_data_in_code_info",
];

const TBD: &str = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n\
    install-name: '/usr/lib/libSystem.B.dylib'\ncurrent-version: 1319\n\
    exports:\n  - targets: [ arm64-macos ]\n    \
    symbols: [ _printf, _puts, dyld_stub_binder, __tlv_bootstrap, ___cxa_allocate_exception, ___cxa_throw,\n\
    ___cxa_free_exception, ___cxa_begin_catch, ___cxa_end_catch, ___cxa_guard_acquire, ___cxa_guard_release,\n\
    ___cxa_guard_abort, ___gxx_personality_v0, __Unwind_Resume, __ZSt9terminatev, __ZdlPv, __ZTIi,\n\
    _objc_msgSend, __objc_empty_cache, __ZTVN10__cxxabiv117__class_type_infoE, __ZTVN10__cxxabiv120__si_class_type_infoE ]\n...\n";

/// The units' own image, for [`Macho::dylib`].
const DYLIB: &str = "libfuzz.dylib";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arch {
    Arm64,
    X86_64,
}

impl Arch {
    fn name(self) -> &'static str {
        match self {
            Arch::Arm64 => "arm64",
            Arch::X86_64 => "x86_64",
        }
    }
}

#[derive(Clone)]
struct Macho {
    arch: Arch,
    dialect: Dialect,
    /// The real SDK, when `xcrun` has one.
    sdk: Option<String>,
    /// Objects named as rustc's codegen units, which may come and go
    /// between links of one command line.
    units: bool,
    /// Units are linked into a dylib, which the hub's program loads.
    dylib: bool,
}

impl Macho {
    /// Units in C++, with what `bald-test-support-relink-cxx` adds.
    fn cxx(mut self) -> Macho {
        self.dialect.cxx = true;
        self.dialect.opt_levels = &["-O1", "-O2", "-Os", "-g", "-femit-dwarf-unwind=always"];
        self
    }

    fn dylib(mut self) -> Macho {
        // The program needs every name.
        self.dialect.visibilities = DEFAULT_ONLY;
        self.dylib = true;
        self
    }

    fn incremental(&self, spec: &Spec) -> bool {
        if self.patched() {
            !spec.flags(PATCHED_FLAGS).contains(&"--no-incremental")
        } else {
            spec.flags(FLAGS).contains(&"--incremental")
        }
    }

    /// Whether links are incremental unless a flag turns that off.
    fn patched(&self) -> bool {
        self.dialect.cxx || self.arch == Arch::X86_64
    }

    /// What every link starts with; `out` holds the cache.
    fn command(&self, spec: &Spec, out: &Path, image: &str, cache: bool) -> Command {
        let mut command = Command::new(bald_test_support_base::bald_executable());
        if cache {
            command.env("BALD_CACHE", out.join(format!("{image}.cache")));
        } else {
            command.env("BALD_CACHE", "0");
        }
        let sdk = self.sdk.clone().unwrap_or_else(|| spec.aux.join("sdk").display().to_string());
        command
            .args(["--no-fork", "--stats", "-arch", self.arch.name()])
            .args(["-platform_version", "macos", "11", "11", "-syslibroot", &sdk])
            // rustc names its libraries after its objects, which a codegen
            // unit's coming or going needs.
            .args(if self.units { &[] } else { self.libraries() })
            .args(self.patched().then_some("--incremental"))
            .args(spec.flags(self.link_flags()).iter().flat_map(|f| f.split(' ')))
            .arg("-o")
            .arg(out.join(image));
        command
    }

    fn libraries(&self) -> &'static [&'static str] {
        // The stand-in SDK's one library has everything.
        if self.dialect.cxx && self.sdk.is_some() { &["-lc++", "-lobjc", "-lSystem"] } else { &["-lSystem"] }
    }
}

impl Format for Macho {
    fn name(&self) -> String {
        format!(
            "macho {}{}{}{}",
            self.arch.name(),
            if self.units { " units" } else { "" },
            if self.dialect.cxx { " c++" } else { "" },
            if self.dylib { " dylib" } else { "" }
        )
    }

    fn dialect(&self) -> &Dialect {
        &self.dialect
    }

    fn object_suffix(&self) -> &'static str {
        if self.units { "rcgu.o" } else { "o" }
    }

    fn setup(&self, dir: &Path) -> Result<(), String> {
        let lib = dir.join("aux/sdk/usr/lib");
        std::fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
        let stub = TBD.replace("arm64", self.arch.name());
        for name in ["libSystem.tbd", "libSystem.B.tbd"] {
            std::fs::write(lib.join(name), &stub).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    fn compile(&self, source: &Path, object: &Path, flags: &[&str]) -> Result<(), String> {
        let mut wrapper = None;
        if self.dialect.cxx {
            // An Objective-C object, even one with no class, holds a
            // record that few patches allow to change.
            let text = std::fs::read_to_string(source).map_err(|e| e.to_string())?;
            let path = source.with_extension(if text.contains("@interface") { "mm" } else { "cc" });
            let name = source.file_name().unwrap().display();
            std::fs::write(&path, format!("extern \"C\" {{\n#include \"{name}\"\n}}\n")).map_err(|e| e.to_string())?;
            wrapper = Some(path);
        }
        let mut command = Command::new(if self.dialect.cxx { "clang++" } else { "clang" });
        command.args(["-target", &format!("{}-apple-macos11", self.arch.name()), "-c"]);
        for flag in flags {
            match *flag {
                "-g" => command.args(["-O0", "-g"]),
                flag => command.arg(flag),
            };
        }
        checked(command.input_output(wrapper.as_deref().unwrap_or(source), object), 120).map(drop)
    }

    fn archive(&self, archive: &Path, members: &[PathBuf]) -> Result<(), String> {
        checked(Command::new("ar").arg("rcs").arg(archive).args(members), 60).map(drop)
    }

    fn link_flags(&self) -> &[&'static str] {
        if self.patched() { PATCHED_FLAGS } else { FLAGS }
    }

    fn has_order(&self) -> bool {
        true
    }

    fn write_aux(&self, spec: &Spec) -> Result<(), String> {
        if let Some(names) = spec.ordered_functions() {
            let text: String = names.iter().map(|n| format!("_{n}\n")).collect();
            let path = spec.aux.join("order.txt");
            bald_test_support_base::fs::write_if_changed(&path, &text).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    fn link(&self, spec: &Spec, out: &Path, cache: bool) -> LinkRun {
        let mut run = LinkRun::default();
        let libraries = if self.units { self.libraries() } else { &[] };
        let mut command = self.command(spec, out, if self.dylib { DYLIB } else { "prog" }, cache);
        if spec.config.order.is_some() {
            command.arg("-order_file").arg(spec.aux.join("order.txt"));
        }
        if self.dylib {
            // Nothing in the dylib asks for an archive's members.
            command.args(["-dylib", "-all_load", "-install_name", &format!("@executable_path/{DYLIB}")]);
        } else {
            command.arg(spec.hub);
        }
        run.run(command.args(spec.objects).args(spec.archive).args(libraries));
        if self.dylib {
            let mut command = self.command(spec, out, "prog", cache);
            run.run(command.arg(spec.hub).arg(out.join(DYLIB)).args(libraries));
            run.outputs.push(DYLIB.into());
        }
        run.outputs.push("prog".into());
        run
    }

    fn compare(
        &self,
        live: &Path,
        scratch: &Path,
        verdicts: &[Verdict],
        diverged: bool,
        spec: &Spec,
    ) -> Result<Same, String> {
        let bytes = bytes_equal(live, scratch);
        let incremental = self.incremental(spec);
        let patched = diverged || verdicts.contains(&Verdict::Patch);
        if bytes.is_ok() || !(incremental && patched) {
            return bytes.map(|()| Same::Bytes);
        }
        let (a, b) = (Image::read(live)?, Image::read(scratch)?);
        // A patch keeps atoms a scratch -dead_strip link drops.
        let dead_strip = spec.flags(self.link_flags()).contains(&"-dead_strip");
        let kept = |x: Vec<String>, y: &[String]| {
            let first = |line: &str| line.split([' ', ':', '+']).next().unwrap_or("").to_owned();
            let names: std::collections::BTreeSet<String> = y.iter().map(|l| first(l)).collect();
            x.into_iter().filter(|l| !dead_strip || names.contains(&first(l))).collect()
        };
        let (symbols, code) = (b.symbol_view(), b.code_view());
        let (exports, unwind) = (b.export_view(), b.unwind_view());
        for (what, x, y) in [
            ("symbols", kept(a.symbol_view(), &symbols), symbols),
            ("code", kept(a.code_view(), &code), code),
            ("data", a.data_view(spec), b.data_view(spec)),
            ("fixups", a.fixup_view(), b.fixup_view()),
            ("exports", kept(a.export_view(), &exports), exports),
            ("unwind", kept(a.unwind_view(), &unwind), unwind),
        ] {
            if x != y {
                let first = x.iter().zip(&y).position(|(p, q)| p != q).unwrap_or(x.len().min(y.len()));
                return Err(format!(
                    "{}: {what} differ from the scratch link symbolically at entry {first}:\n  live    {:?}\n  scratch {:?}",
                    live.display(),
                    x.get(first),
                    y.get(first)
                ));
            }
        }
        Ok(Same::Behaviour)
    }

    fn images(&self) -> usize {
        1 + usize::from(self.dylib)
    }

    fn run(&self, out: &Path) -> Option<Result<String, String>> {
        if self.arch == Arch::Arm64 && can_execute_macho() {
            return Some(checked(&mut Command::new(out.join("prog")), 60));
        }
        // Elsewhere, a Python that has Unicorn.
        let python = std::env::var_os("BALD_RELINK_FUZZ_EMULATOR")?;
        let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/macho_dyld_emulator.py");
        let mut command = Command::new(python);
        command.arg(script).arg(self.arch.name()).arg(out.join("prog"));
        command.args(self.dylib.then(|| out.join(DYLIB)));
        // It says in its report why a program failed, and exits with zero.
        let report = checked(&mut command, 120);
        Some(report.and_then(|report| if report.starts_with("{\"exit\": 0, ") { Ok(report) } else { Err(report) }))
    }
}

/// What the instructions so far left in each register.
#[derive(Default)]
struct Decoder {
    /// Pages ADRP loaded.
    pages: [Option<u64>; 32],
    /// Addresses ADR, ADRP+ADD or a GOT load computed.
    addresses: [Option<u64>; 32],
}

impl Decoder {
    fn set(&mut self, register: usize, page: Option<u64>, address: Option<u64>) {
        self.pages[register] = page;
        self.addresses[register] = address;
    }
}

/// A linked image, read for symbolic comparison.
struct Image {
    path: PathBuf,
    data: Vec<u8>,
    arm64: bool,
    sections: Vec<MachoSection>,
    /// Defined symbols by address.
    symbols: BTreeMap<u64, String>,
    /// Stub and GOT slots, by the import (or `LOCAL`) they serve.
    indirect: BTreeMap<u64, String>,
    chained: bool,
    /// Where a function a patch moved now starts, by its name: its symbol
    /// keeps the old address, which holds a jump there.
    moved: BTreeMap<u64, String>,
}

fn hex(token: &str) -> Option<u64> {
    u64::from_str_radix(token.strip_prefix("0x")?, 16).ok()
}

/// Cut a function at the slack the incremental layout fills: trailing
/// fill, the first two trap words in a row (code never has them), or a
/// trap word straight after a return or unconditional branch (code never
/// falls into one there), after which a patch may have left a jump to where
/// a function moved.
fn trim_fill(words: &mut Vec<u32>) {
    let trap = |w: &u32| [0, 0xd420_0000, 0xd420_0020].contains(w);
    // ret, retaa, retab, br and b.
    let leaves = |w: u32| {
        w & 0xffff_fc1f == 0xd65f_0000
            || w & 0xffff_fbff == 0xd65f_0bff
            || w & 0xffff_fc1f == 0xd61f_0000
            || w & 0xfc00_0000 == 0x1400_0000
    };
    let fill = words.windows(2).position(|pair| pair.iter().all(trap) || (leaves(pair[0]) && trap(&pair[1])));
    if let Some(at) = fill {
        // Keep a return or branch; cut from the first fill word.
        words.truncate(if trap(&words[at]) { at } else { at + 1 });
    }
    while words.last().is_some_and(|w| trap(w) || *w == 0xd503_201f) {
        words.pop();
    }
}

fn sign_extend(value: u64, bits: u32) -> i64 {
    ((value << (64 - bits)) as i64) >> (64 - bits)
}

impl Image {
    fn read(path: &Path) -> Result<Image, String> {
        let data = std::fs::read(path).map_err(|e| e.to_string())?;
        let sections = macho_sections(&data).1;
        let mut symbols = BTreeMap::new();
        for symbol in symbol_table(&data) {
            let defined = symbol.n_type & 0xe0 == 0 && symbol.n_type & 0x0e == 0x0e;
            if defined && !symbol.name.starts_with("ltmp") && !symbol.name.starts_with('l') {
                symbols.insert(symbol.n_value, symbol.name);
            }
        }
        let mut indirect = BTreeMap::new();
        for line in objdump(&["--macho", "--indirect-symbols"], path).lines() {
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if let (Some(address), Some(name)) = (tokens.first().and_then(|t| hex(t)), tokens.last()) {
                indirect.insert(address, (*name).to_owned());
            }
        }
        let chained = load_commands(&data).iter().any(|c| c.cmd == LC_DYLD_CHAINED_FIXUPS);
        let arm64 = Le::get_at::<u32>(&data, 4) == 0x0100_000c;
        let mut image =
            Image { path: path.to_owned(), chained, data, arm64, sections, symbols, indirect, moved: BTreeMap::new() };
        // A moved body keeps a local of its name, for backtraces: the jump
        // to it alone stands for the function here.
        let bodies: BTreeMap<u64, String> = (image.symbols.iter())
            .filter_map(|(&from, name)| Some((image.jump(from).filter(|&to| to != from)?, name)))
            .filter(|(to, name)| image.symbols.get(to) == Some(name))
            .map(|(to, name)| (to, name.clone()))
            .collect();
        image.symbols.retain(|address, _| !bodies.contains_key(address));
        image.moved = image.moved_bodies();
        image.moved.extend(bodies);
        Ok(image)
    }

    /// Where the code at `from` goes, if it starts with a jump.
    fn jump(&self, from: u64) -> Option<u64> {
        let text = self.section_of(from).filter(|section| section.name == "__text")?;
        if !self.arm64 {
            let bytes = self.bytes(text, from, 5);
            return (bytes.first() == Some(&0xe9) && bytes.len() == 5)
                .then(|| from.wrapping_add_signed(5 + i64::from(Le::get_at::<u32>(&bytes, 1).cast_signed())));
        }
        let word = u32::from_le_bytes(self.bytes(text, from, 4).try_into().ok()?);
        (word & 0xfc00_0000 == 0x1400_0000)
            .then(|| self.through_jumps(from.wrapping_add_signed(sign_extend(u64::from(word) & 0x3ff_ffff, 26) * 4)))
    }

    /// Functions whose code is a single jump to an unnamed address in `__text`.
    fn moved_bodies(&self) -> BTreeMap<u64, String> {
        let mut moved = BTreeMap::new();
        if !self.arm64 {
            // An x86-64 function may itself end in such a jump, at once:
            // only those whose bodies have a name are known.
            return moved;
        }
        for text in self.sections.iter().filter(|s| s.name == "__text") {
            let limit = text.address + text.size;
            let starts: Vec<(&u64, &String)> = self.symbols.range(text.address..limit).collect();
            for (index, &(&start, name)) in starts.iter().enumerate() {
                let end = starts.get(index + 1).map_or(limit, |n| *n.0);
                let mut words = self.words(text, start, end);
                trim_fill(&mut words);
                if let [jump] = words[..]
                    && jump & 0xfc00_0000 == 0x1400_0000
                {
                    let body = self
                        .through_jumps(start.wrapping_add_signed(sign_extend(u64::from(jump) & 0x3ff_ffff, 26) * 4));
                    if text.address <= body && body < limit && !self.symbols.contains_key(&body) {
                        moved.insert(body, name.clone());
                    }
                }
            }
        }
        moved
    }

    fn words(&self, text: &MachoSection, start: u64, end: u64) -> Vec<u32> {
        let bytes = self.bytes(text, start, (end - start) as usize);
        bytes.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect()
    }

    /// Whether an indirect-table name is this image's own.
    fn local(&self, name: &str) -> bool {
        name == "LOCAL" || self.symbols.values().any(|n| n == name)
    }

    /// An empty section (an incremental image's unused reserve) shares its
    /// address with the next one, which owns what is there.
    fn section_of(&self, address: u64) -> Option<&MachoSection> {
        (self.sections.iter().find(|s| s.address <= address && address < s.address + s.size))
            .or_else(|| self.sections.iter().find(|s| s.size == 0 && s.address == address))
    }

    fn bytes(&self, section: &MachoSection, address: u64, len: usize) -> Vec<u8> {
        if section.file_offset == 0 {
            return vec![0; len];
        }
        let start = section.file_offset as usize + (address - section.address) as usize;
        self.data[start..(start + len).min(self.data.len())].to_vec()
    }

    /// Name an address by what is there.
    fn name(&self, address: u64) -> String {
        if let Some(import) = self.indirect.get(&address) {
            return format!("[{import}]");
        }
        let Some(section) = self.section_of(address) else {
            return format!("{address:#x}");
        };
        // Literal pools are deduplicated and appended to: name by value.
        if let Some(size) = section.name.strip_prefix("__literal").and_then(|n| n.parse().ok()) {
            return format!("literal {:02x?}", self.bytes(section, address, size));
        }
        if section.name == "__cstring" {
            let text = self.bytes(section, address, 64);
            let end = text.iter().position(|&b| b == 0).unwrap_or(text.len());
            return format!("{:?}", String::from_utf8_lossy(&text[..end]));
        }
        let symbol = self.symbols.range(section.address..=address).next_back();
        let moved = self.moved.range(section.address..=address).next_back();
        let nearest = match (symbol, moved) {
            (Some(symbol), Some(moved)) => Some(if moved.0 > symbol.0 { moved } else { symbol }),
            (symbol, moved) => symbol.or(moved),
        };
        match nearest {
            Some((start, name)) => format!("{name}+{:#x}", address - start),
            None => format!("{}+{:#x}", section.name, address - section.address),
        }
    }

    fn symbol_view(&self) -> Vec<String> {
        let body = |s: &Symbol| s.n_type == 0x0e && self.moved.get(&s.n_value) == Some(&s.name);
        let mut view: Vec<String> = symbol_table(&self.data)
            .into_iter()
            .filter(|s| s.n_type & 0xe0 == 0 && !s.name.starts_with("ltmp") && !body(s))
            .map(|s| {
                let section = (s.n_sect > 0)
                    .then(|| self.sections.get(s.n_sect as usize - 1))
                    .flatten()
                    .map_or("", |section| section.name.as_str());
                format!("{} {:#x} {section}", s.name, s.n_type)
            })
            .collect();
        view.sort();
        view
    }

    /// Every function's instructions, PC-relative operands named.
    fn code_view(&self) -> Vec<String> {
        // Not decoded for x86-64: running the program compares it.
        if !self.arm64 {
            return Vec::new();
        }
        // By function name: a patch may have moved functions.
        let mut functions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let texts = self.sections.iter().filter(|s| s.name == "__text");
        for text in texts {
            let starts: Vec<(&u64, &String)> = self.symbols.range(text.address..text.address + text.size).collect();
            for (index, &(&start, name)) in starts.iter().enumerate() {
                let end = starts.get(index + 1).map_or(text.address + text.size, |n| *n.0);
                // A moved function's code is where its jump goes.
                let (start, end) = match self.moved.iter().find(|(_, moved)| *moved == name) {
                    Some((&body, _)) => {
                        let next = self.symbols.range(body + 1..).next().map(|(&at, _)| at);
                        let next_moved = self.moved.range(body + 1..).next().map(|(&at, _)| at);
                        let limit = text.address + text.size;
                        (body, next.into_iter().chain(next_moved).fold(limit, u64::min))
                    }
                    None => (start, end),
                };
                let mut words = self.words(text, start, end);
                trim_fill(&mut words);
                let mut state = Decoder::default();
                let view = functions.entry((*name).clone()).or_default();
                for (at, &word) in words.iter().enumerate() {
                    let pc = start + 4 * at as u64;
                    if let Some(text) = self.decode(pc, word, &mut state) {
                        view.push(format!("{name}: {text}"));
                    }
                }
            }
        }
        functions.into_values().flatten().collect()
    }

    /// One instruction, its PC-relative operand named. Linkers may
    /// rewrite ADRP+ADD to NOP+ADR, ADRP+LDR (and ADRP+ADD+LDR) to an LDR
    /// literal, and a GOT load of a local address to that address, so
    /// address computations print nothing: the registers they fill are
    /// tracked, and a load through one prints as a load from its target.
    fn decode(&self, pc: u64, word: u32, state: &mut Decoder) -> Option<String> {
        let w = u64::from(word);
        let target = |offset: i64| pc.wrapping_add_signed(offset);
        if word == 0xd503_201f {
            return None;
        }
        // A call clobbers the argument and temporary registers.
        if word & 0xfc00_0000 == 0x9400_0000 || word & 0xffff_fc1f == 0xd63f_0000 {
            *state = Decoder::default();
        }
        if word & 0x7c00_0000 == 0x1400_0000 {
            let to = self.through_jumps(target(sign_extend(w & 0x3ff_ffff, 26) * 4));
            return Some(format!("{:08x} {}", word & 0xfc00_0000, self.name(to)));
        }
        if word & 0xff00_0010 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
            let to = target(sign_extend((w >> 5) & 0x7ffff, 19) * 4);
            return Some(format!("{:08x} {}", word & 0xff00_001f, self.name(to)));
        }
        if word & 0x7e00_0000 == 0x3600_0000 {
            let to = target(sign_extend((w >> 5) & 0x3fff, 14) * 4);
            return Some(format!("{:08x} {}", word & 0xfff8_001f, self.name(to)));
        }
        let rd = (word & 31) as usize;
        let rn = ((word >> 5) & 31) as usize;
        let immediate = (((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3);
        if word & 0x9f00_0000 == 0x1000_0000 {
            state.set(rd, None, Some(target(sign_extend(immediate, 21))));
            return None;
        }
        if word & 0x9f00_0000 == 0x9000_0000 {
            let page = (pc & !0xfff).wrapping_add_signed(sign_extend(immediate, 21) << 12);
            state.set(rd, Some(page), None);
            return None;
        }
        if word & 0xffc0_0000 == 0x9100_0000
            && let Some(page) = state.pages[rn]
        {
            state.set(rd, None, Some(page + ((w >> 10) & 0xfff)));
            return None;
        }
        // LDR (literal): opc 00 is 32-bit, 01 64-bit, 10 LDRSW.
        if word & 0x3b00_0000 == 0x1800_0000 {
            let to = target(sign_extend((w >> 5) & 0x7ffff, 19) * 4);
            let kind = ["ldr32", "ldr64", "ldrsw", "prfm"][(w >> 30) as usize];
            let kind = if word & 0x0400_0000 != 0 { "vector" } else { kind };
            return self.load(kind, rd, to, state);
        }
        if word & 0x3b00_0000 == 0x3900_0000
            && let Some(base) = state.addresses[rn].or(state.pages[rn])
        {
            let size = w >> 30;
            let opc = (w >> 22) & 3;
            let vector = word & 0x0400_0000 != 0;
            let scale = if vector && size == 0 && opc & 2 != 0 { 4 } else { size };
            let to = base + (((w >> 10) & 0xfff) << scale);
            let kind = match (vector, size, opc) {
                (false, 2, 1) => "ldr32",
                (false, 3, 1) => "ldr64",
                (false, 2, 2) => "ldrsw",
                _ => {
                    if !vector && opc != 0 {
                        state.set(rd, None, None);
                    }
                    return Some(format!("{:08x} {}", word & 0xffc0_001f, self.name(to)));
                }
            };
            return self.load(kind, rd, to, state);
        }
        // LDP/STP (signed offset) through a known address.
        if word & 0x3a00_0000 == 0x2800_0000
            && (w >> 23) & 3 == 2
            && let Some(base) = state.addresses[rn]
        {
            // opc: 32/64-bit (and LDPSW), or S/D/Q registers.
            let opc = w >> 30;
            let scale = if (w >> 26) & 1 == 1 { 2 + opc } else { 2 + (opc >> 1) };
            let to = base.wrapping_add_signed(sign_extend((w >> 15) & 0x7f, 7) << scale);
            if word & 0x0040_0000 != 0 {
                state.set(rd, None, None);
                state.set(((w >> 10) & 31) as usize, None, None);
            }
            return Some(format!("{:08x} {}", word & 0xffc0_7c1f, self.name(to)));
        }
        Some(format!("{word:08x}"))
    }

    /// Where a branch to `to` ends up: a patch that moves a function may
    /// leave a jump to it at its old address.
    fn through_jumps(&self, mut to: u64) -> u64 {
        for _ in 0..4 {
            if self.symbols.contains_key(&to) {
                break;
            }
            let Some(section) = self.section_of(to).filter(|s| s.name == "__text") else {
                break;
            };
            let word = u32::from_le_bytes(self.bytes(section, to, 4).try_into().unwrap());
            if word & 0xfc00_0000 != 0x1400_0000 {
                break;
            }
            to = to.wrapping_add_signed(sign_extend(u64::from(word) & 0x3ff_ffff, 26) * 4);
        }
        to
    }

    /// A load of `rt` from `from`. A 64-bit load of a GOT or thread-pointer
    /// slot that holds a local address fills `rt` with that address.
    fn load(&self, kind: &str, rt: usize, from: u64, state: &mut Decoder) -> Option<String> {
        let section = self.section_of(from);
        let local_slot = self.indirect.get(&from).is_some_and(|name| self.local(name))
            || section.is_some_and(|s| s.name == "__thread_ptrs");
        if kind == "ldr64"
            && local_slot
            && let Some(section) = section
        {
            let raw = u64::from_le_bytes(self.bytes(section, from, 8).try_into().unwrap());
            // Classic images hold the address; chained ones (64-bit
            // offset format) its offset in the low 36 bits.
            // A weak definition's own slot may be bound: it holds an
            // import's number, which is a layout choice.
            if self.chained && raw >> 63 != 0 {
                state.set(rt, None, None);
                return Some(format!("{kind} r{rt} {}", self.name(from)));
            }
            let to = if self.chained {
                let (target, base) = (raw & 0xf_ffff_ffff, self.base());
                if target >= base { target } else { base + target }
            } else {
                raw
            };
            state.set(rt, None, Some(to));
            return None;
        }
        if kind != "vector" {
            state.set(rt, None, None);
        }
        Some(format!("{kind} r{rt} {}", self.name(from)))
    }

    /// The model's globals, element by element.
    fn data_view(&self, spec: &Spec) -> Vec<String> {
        let by_name: BTreeMap<&str, u64> = self.symbols.iter().map(|(a, n)| (n.as_str(), *a)).collect();
        let mut view = Vec::new();
        for unit in &spec.program.units {
            for global in &unit.globals {
                let name = match global.kind {
                    Kind::Tls => format!("_{}$tlv$init", global.name),
                    Kind::Data | Kind::Rodata | Kind::Bss | Kind::Custom => format!("_{}", global.name),
                };
                let Some(&address) = by_name.get(name.as_str()) else {
                    continue;
                };
                let section = self.section_of(address).unwrap();
                let bytes = self.bytes(section, address, global.values.len() * 4);
                view.push(format!("{name}: {bytes:02x?}"));
            }
        }
        view
    }

    fn fixup_view(&self) -> Vec<String> {
        let mut text = String::new();
        for flag in ["--dyld-info", "--bind", "--weak-bind", "--lazy-bind", "--rebase"] {
            text.push_str(&objdump(&["--macho", flag], &self.path));
        }
        let mut view: Vec<String> = text
            .lines()
            .filter(|line| line.starts_with("__"))
            .map(|line| {
                line.split_whitespace()
                    .filter(|t| t.len() != 18 || !t.starts_with("0x"))
                    .map(|t| match hex(t) {
                        // Eight digits or more: an address, not a number.
                        Some(address) if t.len() >= 10 => self.name(address),
                        _ => t.to_owned(),
                    })
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            // GOT and thread-pointer slots for local addresses are a layout
            // choice; the code view follows every load through them.
            .filter(|line| {
                // `--bind` lines name no kind; `--dyld-info` rebases have as many fields.
                let bind = line.contains(" bind ") || (line.split(' ').count() >= 6 && !line.contains(" rebase "));
                !line.contains("__thread_ptrs") && (bind || !line.contains("__got"))
            })
            .collect();
        view.sort();
        view.dedup();
        view
    }

    fn export_view(&self) -> Vec<String> {
        let mut view: Vec<String> = objdump(&["--macho", "--exports-trie"], &self.path)
            .lines()
            .filter_map(|line| {
                let (address, rest) = line.split_once(' ')?;
                Some(format!("{} {}", rest.trim(), self.name(hex(address)?)))
            })
            .collect();
        view.sort();
        view
    }

    /// Where the image is linked: a dylib at zero.
    fn base(&self) -> u64 {
        self.sections.iter().find(|s| s.segment == "__TEXT").map_or(0, |s| s.address & !0xffff_ffff)
    }

    fn unwind_view(&self) -> Vec<String> {
        let base = self.base();
        let mut view: Vec<String> = objdump(&["--macho", "--unwind-info"], &self.path)
            .lines()
            .filter_map(|line| {
                let offset = line.split("function offset=").nth(1)?;
                let offset = hex(offset.split(',').next()?)?;
                let encoding = line.split("encoding").nth(1)?.split('=').nth(1)?;
                let encoding = hex(encoding.split_whitespace().next()?)?;
                (encoding != 0).then(|| format!("{} {encoding:#x}", self.name(base + offset)))
            })
            .collect();
        view.sort();
        view.dedup();
        view
    }
}

fn macho() -> Option<Macho> {
    if !have_tools() {
        eprintln!("skipping: arm64 toolchain unavailable");
        return None;
    }
    Some(Macho {
        arch: Arch::Arm64,
        dialect: Dialect {
            tls: true,
            weak: true,
            visibilities: HIDDEN_VISIBILITIES,
            opt_levels: &["-O1", "-O2", "-Os", "-g"],
            hub_tail: MAIN,
            call_hook: None,
            data_hook: None,
            table: None,
            custom_section: Some("__DATA,__fuzz"),
            imports: &[],
            shapes: false,
            archives: false,
            wasm: None,
            cxx: false,
        },
        sdk: sdk_path(),
        units: false,
        dylib: false,
    })
}

#[test]
fn macho_x86_64_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&Macho { arch: Arch::X86_64, ..macho }, 3, 12);
    }
}

#[test]
fn macho_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&macho, 3, 12);
    }
}

#[test]
fn macho_cxx_relinks_match_scratch_links() {
    let Some(macho) = macho() else { return };
    for arch in [Arch::Arm64, Arch::X86_64] {
        fuzz(&Macho { arch, ..macho.clone() }.cxx(), 2, 12);
    }
}

#[test]
fn macho_dylib_relinks_match_scratch_links() {
    let Some(macho) = macho() else { return };
    for arch in [Arch::Arm64, Arch::X86_64] {
        fuzz(&Macho { arch, ..macho.clone() }.cxx().dylib(), 2, 12);
    }
}

/// Each new version of a unit is an object of another name, as rustc's
/// codegen units are when it repartitions a crate: `--incremental` patches
/// remove the old objects and add the new ones.
#[test]
fn macho_codegen_unit_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&Macho { units: true, ..macho }, 3, 12);
    }
}

/// The symbolic comparison is not vacuous: retargeting one branch, keeping
/// every byte's position, is a difference.
#[test]
fn symbolic_comparison_sees_a_misdirected_call() {
    let Some(macho) = macho() else { return };
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::create_dir_all(path("aux")).unwrap();
    macho.setup(dir.path()).unwrap();
    std::fs::write(
        path("a.c"),
        "__attribute__((noinline)) int f(int x) { return x + 1; }\n\
         __attribute__((noinline)) int g(int x) { return x + 2; }\n\
         int main(int argc, char **argv) { return f(argc); }\n",
    )
    .unwrap();
    macho.compile(&path("a.c"), &path("a.o"), &["-O1"]).unwrap();
    bald_test_support_macho::macho::link_command()
        .args(["-arch", "arm64", "-syslibroot"])
        .arg(path("aux/sdk"))
        .args(["-lSystem", "-o"])
        .arg(path("prog"))
        .arg(path("a.o"))
        .checked_output();
    let mut bytes = std::fs::read(path("prog")).unwrap();
    let symbols = symbol_table(&bytes);
    let at = |name: &str| symbols.iter().find(|s| s.name == name).unwrap().n_value;
    let text = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__text").unwrap();
    let offset = |address: u64| (address - text.address + u64::from(text.file_offset)) as usize;
    let call = (at("_main")..at("_main") + 64)
        .step_by(4)
        .find(|&pc| Le::get_at::<u32>(&bytes, offset(pc)) & 0x7c00_0000 == 0x1400_0000)
        .unwrap();
    let opcode = Le::get_at::<u32>(&bytes, offset(call)) & 0xfc00_0000;
    let word = opcode | ((at("_g").wrapping_sub(call) >> 2) as u32 & 0x3ff_ffff);
    bytes[offset(call)..offset(call) + 4].copy_from_slice(&word.to_le_bytes());
    std::fs::write(path("misdirected"), bytes).unwrap();
    let (good, bad) = (Image::read(&path("prog")).unwrap(), Image::read(&path("misdirected")).unwrap());
    assert_eq!(good.code_view(), Image::read(&path("prog")).unwrap().code_view());
    assert_ne!(good.code_view(), bad.code_view());
}

const SCENARIO: &[Edit] = &[
    Edit::BodyConstant(0, 0),
    Edit::DataValues(0, 0),
    Edit::ToggleArchive(1),
    Edit::BodyConstant(1, 0),
    Edit::Touch(0),
    Edit::Racy(0, 0),
    Edit::ToggleSymlink(0),
    Edit::BodyConstant(0, 0),
    Edit::Revert(0),
    Edit::Order,
    // --incremental: atoms grow, move and appear.
    Edit::LinkFlag(0),
    Edit::BodyResize(0, 0),
    Edit::BodyResize(1, 0),
    Edit::AddFunc(0),
    Edit::Rewire(0, 0),
    Edit::GlobalResize(0, 0),
    Edit::AddGlobal(1),
    Edit::ToggleWeak(0, 0),
    Edit::Visibility(1, 0),
    Edit::RemoveFunc(1, 0),
    Edit::LinkFlag(2),
    Edit::BodyResize(0, 1),
    Edit::DataValues(1, 0),
];

#[test]
fn macho_scenarios_match_scratch_links() {
    if let Some(macho) = macho() {
        for seed in [401, 402] {
            eprintln!("{:?}", scenario(&macho, seed, SCENARIO));
        }
    }
}

const UNIT_SCENARIO: &[Edit] = &[
    Edit::LinkFlag(0),
    Edit::BodyConstant(0, 0),
    Edit::BodyResize(1, 0),
    Edit::AddUnit,
    Edit::AddFunc(0),
    Edit::RemoveUnit(1),
    Edit::Rewire(0, 0),
    Edit::Revert(0),
    Edit::BodyConstant(0, 0),
];

/// Codegen units that come and go under `--incremental`, as rustc's do.
#[test]
fn macho_codegen_unit_scenarios_match_scratch_links() {
    if let Some(macho) = macho() {
        let macho = Macho { units: true, ..macho };
        for seed in [411, 412] {
            eprintln!("{:?}", scenario(&macho, seed, UNIT_SCENARIO));
        }
    }
}

/// A patch that moved the next function may leave a single fill word after a
/// `ret` and then a forwarding `b`: that is slack, not code to compare.
#[test]
fn fill_after_a_return_ends_the_function() {
    let (ret, b, nop) = (0xd65f_03c0, 0x1400_0010, 0xd503_201f);
    let mut words = vec![0x1100_0400, ret, 0, b];
    trim_fill(&mut words);
    assert_eq!(words, [0x1100_0400, ret]);
    let mut words = vec![0x1100_0400, ret, 0xd420_0020, nop, b];
    trim_fill(&mut words);
    assert_eq!(words, [0x1100_0400, ret]);
    // A call that does not return is followed by a trap the code keeps.
    let mut words = vec![0x9400_0010, 0xd420_0020, 0x1100_0400, ret];
    trim_fill(&mut words);
    assert_eq!(words, [0x9400_0010, 0xd420_0020, 0x1100_0400, ret]);
}

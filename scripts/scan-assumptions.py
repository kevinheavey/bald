#!/usr/bin/env python3
"""Check observable assumptions of `tracked_loads` on the GNU survey.

The theorem in verification/aeneas/GroupLinks.lean says that Bald's archive scan
loads the members of the reference linker. This compiles Bald in a copy of the
commit with code that writes down the table, the queue, the symbols and the
tracker before the scan, and each load. It checks the last completed scan for
the links of verification/link_reference_covered.py in GNU mode. These tests are written by hand from the Lean text: they are evidence, not a proof.
Replay uses the same rows and ranks. It does not verify parsing, Command.placed,
intermediate atomic states, or the translation. Inactive runs use the scan_loads
route instead of tracked_loads, which requires Mode::All.
"""

import argparse
import ast
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))
from link_reference_covered import commands, FREE, HOSTED, make_archives  # noqa: E402

CRATES = {name: f"crates/bald-resolve-{name}/src/lib.rs" for name in (
    "extract-drain", "extract-chosen", "lazy-table", "scan-order", "map-walk")}
TRACKING = "crates/bald-resolve-group-passes/src/tracking.rs"
FIRST = "    wait_for_first_visits(lazy, chosen, queue, causes, live, &mut scan, *head);\n    *head = queue.len();\n"
NOTED = "        note_extracted(lazy, chosen, members, rename, &mut scan, visit, extracted);\n"
SKIP = "    if !chosen.group_passes.allows(visit) && !script_growth {\n"
END = "    pass_over(lazy, chosen, &mut scan.passed, u128::MAX);\n    Ok(())\n"
TURN = "    while let Some(turn) = scan.pending.pop() {\n"
BOUNDS = r"""        if turn.0.group_pass().1 == u32::MAX || turn.1 == u32::MAX {
            out.push_str("overflow\n");
        }
"""
START = r"""    if let Ok(path) = std::env::var("SCAN_ASSUMPTIONS") {
        std::fs::write(path + ".skips", "")?;
    }
    let mut out = String::new();
    {
        use bald_input_facts::member::LazySym;
        use std::fmt::Write;
        let order = lazy.order();
        let _ = write!(out, "{}{}{}", order.dump(), lazy.dump(), chosen.dump(*head, read_definitions.len()));
        let mut entries = std::collections::BTreeMap::new();
        for input in 0..order.inputs() {
            let _ = writeln!(out, "live\t{input}\t{}", u8::from(live[input]));
            let Some((symbols, meta, resolved)) = members(input) else { continue };
            let _ = writeln!(out, "member\t{input}\t{}\t{}", symbols.iter().count(), resolved.len());
            for (at, (symbol, entry)) in symbols.iter().zip(resolved).enumerate() {
                let local = meta.get(at).is_some_and(|meta| meta.flags & bald_input_facts::member::GsymMeta::LOCAL_REFERENCE != 0);
                let (kind, name) = match symbol {
                    LazySym::StrongUndef(name) => ('U', name),
                    LazySym::WeakUndef(name) => ('w', name),
                    LazySym::Common(name) => ('C', name),
                    LazySym::Def(name) => ('W', name),
                    LazySym::StrongDef(name) => ('T', name),
                };
                let renamed = matches!(kind, 'U' | 'w') && rename(name).is_some();
                let entry = entry.map(|entry| {
                    entries.insert(entry.key(), entry);
                    (entry.key(), lazy.pick(entry, input).index())
                });
                let (key, pick) = entry.unzip();
                let _ = writeln!(out, "row\t{input}\t{kind}\t{}\t{key:?}\t{pick:?}\t{renamed}\t{local}", bald_resolve_scan_order::hex(name));
            }
            if let Some((definitions, references)) = listed.and_then(|lists| lists.member(input)) {
                let definitions: Vec<_> = definitions.iter().map(|(entry, state)| (entry.key(), *state as u8)).collect();
                let _ = writeln!(out, "list\t{input}\t{definitions:?}\t{references:?}");
            }
        }
        for entry in entries.values() {
            out.push_str(&lazy.dump_entry(*entry));
        }
        for (position, entry) in queue.iter().enumerate() {
            let file = match causes.get(position) {
                Some((_, WhyReferrer::File(file))) => Some(file.index()),
                _ => None,
            };
            let _ = writeln!(
                out,
                "queue\t{}\t{:?}\t{file:?}\t{:?}",
                entry.entry.key(),
                entry.member.map(|member| member.index()),
                [entry.upgrade_common, entry.after_provider, entry.in_group, entry.blocked, entry.expression, entry.early,
                    entry.late_expression, entry.local].map(u8::from)
            );
        }
    }
"""
LOADED = r"""        {
            use std::fmt::Write;
            let _ = writeln!(out, "load\t{extracted}\t{visit:?}\t{}", queue.len() - *head);
        }
"""
SKIPPED = r"""        if !live[queue[position].target()]
            && let Ok(path) = std::env::var("SCAN_ASSUMPTIONS")
        {
            std::fs::write(path + ".skips", "yes").unwrap();
        }
"""
TELL = r"""    if let Ok(path) = std::env::var("SCAN_ASSUMPTIONS") {
        for input in 0..lazy.order().inputs() {
            if live[input] {
                out.push_str(&format!("selected\t{input}\n"));
            }
            for entry in members(input).into_iter().flat_map(|(_, _, resolved)| resolved.iter().flatten()) {
                out.push_str(&lazy.dump_entry(*entry).replacen("entry", "after", 1));
            }
        }
        out.push_str(&format!("size\t{}\n", queue.len()));
        let files = std::mem::take(&mut chosen.dumped);
        std::fs::write(path, files + &out)?;
    }
"""
FILES = r"""        for (index, file) in files.iter().enumerate() {
            use bald_input_facts::member::LazySym;
            use bald_resolve_extract_types::ExtractionView;
            use std::fmt::Write;
            let out = &mut chosen.dumped;
            let rows: Vec<(char, &[u8])> = match file.extraction_view() {
                ExtractionView::Dso(dso) if dso.as_needed && !file.group_input_kept() => {
                    let _ = writeln!(out, "left\t{index}");
                    continue;
                }
                // A library that no reference asks for is an empty summary.
                ExtractionView::Summary { lazy: true, name: "", data: &[], .. } => {
                    let _ = writeln!(out, "left\t{index}");
                    continue;
                }
                ExtractionView::Summary { lazy: true, .. } => continue,
                ExtractionView::Dso(dso) => {
                    let _ = writeln!(out, "library\t{index}\t{}\t{}", bald_resolve_scan_order::hex(&dso.soname), dso.as_needed || dso.indirect);
                    let refs = dso.refs.iter().map(|reference| {
                        let strong = reference.kind == bald_dynamic::DsoRefKind::Strong;
                        (if strong { 'U' } else { 'w' }, reference.name)
                    });
                    refs.chain(dso.defs.keys().map(|name| ('T', *name))).collect()
                }
                ExtractionView::Summary { syms, .. } => syms
                    .iter()
                    .map(|symbol| match symbol {
                        LazySym::StrongUndef(name) => ('U', *name),
                        LazySym::WeakUndef(name) => ('w', *name),
                        LazySym::Common(name) => ('C', *name),
                        LazySym::Def(name) => ('W', *name),
                        LazySym::StrongDef(name) => ('T', *name),
                    })
                    .collect(),
                ExtractionView::Object(object) => object.symbols[object.first_global.min(object.symbols.len())..]
                    .iter()
                    .map(|symbol| {
                        let weak = symbol.binding() == 2;
                        let kind = match (symbol.is_undef(), symbol.is_common()) {
                            (true, _) if weak => 'w',
                            (true, _) => 'U',
                            (_, true) => 'C',
                            _ if weak => 'W',
                            _ => 'T',
                        };
                        (kind, object.sym_name(symbol))
                    })
                    .collect(),
            };
            let _ = writeln!(out, "file\t{index}");
            for (kind, name) in rows {
                let renamed = matches!(kind, 'U' | 'w') && rename(name).is_some();
                let (key, pick) = lazy.entry_by_name(keys, name).map(|entry| (entry.key(), lazy.pick(entry, index).index())).unzip();
                let _ = writeln!(out, "row\t{index}\t{kind}\t{}\t{key:?}\t{pick:?}\t{renamed}", bald_resolve_scan_order::hex(name));
            }
        }
"""
CHOSEN = r"""impl Chosen<'_> {
    pub fn dump(&self, head: usize, read_definitions: usize) -> String {
        let clean = [
            (!self.map_walk.has_script(), "script"),
            (self.providers.is_empty(), "providers"),
            (self.walked.is_empty(), "walked"),
            (read_definitions == 0, "read_definitions"),
            (head == 0, "late reference"),
        ];
        let bad: Vec<_> = clean.iter().filter(|fact| !fact.0).map(|fact| fact.1).collect();
        let visits = self.visits().map(|visits| visits.to_vec());
        let mut shadows = String::new();
        for (name, first) in &self.group_shadows {
            shadows += &format!("shadow\t{name}\t{:?}\n", first.map(|file| if file == usize::MAX { -1 } else { file as i64 }));
        }
        format!("chosen\t{}\nvisits\t{visits:?}\n{shadows}{}", bad.join(","), self.group_passes.dump())
    }
}
"""
TRACKER = r"""impl GroupTracking<'_> {
    pub fn dump(&self) -> String {
        match &self.0 {
            Mode::Inactive => "tracker\tInactive\n".to_owned(),
            Mode::Dense(_) => "tracker\tDense\n".to_owned(),
            Mode::Growing(_) => "tracker\tGrowing\n".to_owned(),
            Mode::All(base) => {
                let mut out = format!("tracker\tAll\t{}\n", base.dump_state());
                for (visit, name, event) in &base.eager {
                    out += &format!("eager\t{visit:?}\t{}\t{event:?}\n", bald_resolve_scan_order::hex(name.bytes));
                }
                out
            }
        }
    }
}
"""
STATE = r"""impl GroupPasses<'_> {
    pub(crate) fn dump_state(&self) -> String {
        let fresh = self.deferred.as_ref().is_some_and(|deferred| deferred.is_fresh());
        let roots: Vec<_> = self.flags.iter().map(|(name, flags)| format!("{}:{flags}", bald_resolve_scan_order::hex(name))).collect();
        format!("{}\t{}\t{}\t{fresh}", roots.join(","), self.changed.len(), self.read)
    }
}
"""
FRESH = r"""impl Deferred<'_> {
    pub(super) fn is_fresh(&self) -> bool {
        self.frontier == 0 && self.events.is_empty()
    }
}
"""
TABLE = r"""impl LazyTable {
    pub fn dump(&self) -> String {
        format!("table\t{}\t{}\t{}\n", self.default_guards.len(), self.default_plain.len(), u8::from(self.queries.is_some()))
    }
    pub fn dump_entry(&self, entry: EntryRef<'_>) -> String {
        let (meta, pair) = (self.slots.metadata(entry.ordinal.index()), self.slots.state(entry.ordinal.index()));
        let states = [&pair.regular, &pair.shared].map(|state| state.load(Ordering::Relaxed));
        let providers = self.providers.get(&entry.key()).map(|row| {
            row.iter().map(|one| (one.member.index(), one.strong.map(|member| member.index()))).collect::<Vec<_>>()
        });
        format!("entry\t{}\t{}\t{}\t{states:?}\t{}\t{:?}\t{providers:?}\n", entry.key(), u8::from(entry.multi()),
            u8::from(entry.dup()), meta.any_member.index(), meta.real_member.map(|member| member.index()))
    }
}
"""
ORDER = r"""pub fn hex(name: &[u8]) -> String {
    name.iter().map(|byte| format!("{byte:02x}")).collect()
}
impl ScanOrder {
    pub fn dump(&self) -> String {
        format!("order\t{:?}\t{:?}\t{}\t{}\t{}\n", self.rank, self.start, u8::from(self.read_until.is_some()),
            u8::from(self.lld), u8::from(self.skip_backward))
    }
}
"""
CHOSEN_END = "        chosen\n    }\n    /// The regular input at `file` defines `entry`'s name strongly, including\n"
EDITS = [
    (CRATES["extract-drain"], TURN, TURN + BOUNDS),
    (CRATES["extract-drain"], FIRST, START + FIRST),
    (CRATES["extract-drain"], NOTED, NOTED + LOADED),
    (CRATES["extract-drain"], SKIP, SKIP + SKIPPED),
    (CRATES["extract-drain"], END, TELL + END),
    (CRATES["extract-chosen"], "pub struct Chosen<'link> {\n", "pub struct Chosen<'link> {\n    pub dumped: String,\n"),
    (CRATES["extract-chosen"], CHOSEN_END, FILES + CHOSEN_END),
    ("crates/bald-resolve-extract-drain/Cargo.toml", "[dependencies]\n",
     "[dependencies]\nbald-input-facts.workspace = true\nbald-resolve-scan-order.workspace = true\n"),
    ("crates/bald-resolve-extract-chosen/Cargo.toml", "[dependencies]\n", "[dependencies]\nbald-input-facts.workspace = true\nbald-dynamic.workspace = true\n"),
]
APPENDED = [
    (CRATES["extract-chosen"], CHOSEN), (TRACKING, TRACKER), ("crates/bald-resolve-group-passes/src/lib.rs", STATE),
    ("crates/bald-resolve-group-passes/src/deferred.rs", FRESH), (CRATES["lazy-table"], TABLE), (CRATES["scan-order"], ORDER),
]


def build(tree, target):
    """Compile Bald with the code that writes everything down."""
    for name, before, after in EDITS:
        path = tree / name
        text = path.read_text()
        if text.count(before) != 1:
            raise SystemExit(f"{name} no longer has this once:\n{before}")
        # A dependency that the crate has already is not listed twice.
        lines = [line for line in after.splitlines(keepends=True) if not name.endswith("Cargo.toml") or line == "[dependencies]\n"
                 or f"\n{line.split('.')[0]}." not in text and f"\n{line.split('.')[0]} " not in text]
        path.write_text(text.replace(before, "".join(lines)))
    for name, more in APPENDED:
        path = tree / name
        path.write_text(path.read_text() + "\n" + more)
    subprocess.run(["cargo", "build", "--release", "-p", "bald", "--bin", "bald"], cwd=tree, check=True,
                   env={**os.environ, "CARGO_TARGET_DIR": str(target), "CARGO_PROFILE_RELEASE_DEBUG": "0"})
    return target / "release/bald"


def value(text):
    """What Rust's Debug wrote, as Python."""
    if text == "None":
        return None
    if text.startswith("Some(") and text[5:-1].isdigit():
        return int(text[5:-1])
    return ast.literal_eval(text.replace("Some(", "("))


def visit(text):
    """The rank, pass and archive of a `Visit`."""
    return tuple(int(part.split(":")[1]) for part in text.removeprefix("Visit {").removesuffix("}").split(","))


class Scan:
    """What Bald wrote down about the last scan of a link. `needed` has the libraries that the output names."""

    def __init__(self, text, needed):
        self.files, self.libraries, self.left, self.members, self.rows = [], [], [], {}, defaultdict(list)
        self.hidden, self.selected, self.shadows, self.local = [], set(), {}, defaultdict(set)
        self.lists, self.live, self.entries, self.after, self.queue, self.loads, self.eager = {}, {}, {}, {}, [], [], []
        for line in text.splitlines():
            kind, *rest = line.split("\t")
            if kind == "file":
                self.files.append(int(rest[0]))
            elif kind == "library":
                # Bald leaves out a library that nothing needs. Then the scan has no such file.
                kept = rest[2] == "false" or bytes.fromhex(rest[1]) in needed
                (self.libraries if kept else self.left).append(int(rest[0]))
            elif kind == "left":
                self.left.append(int(rest[0]))
            elif kind == "row":
                self.rows[int(rest[0])].append((rest[1], rest[2], value(rest[3]), value(rest[4]), rest[5] == "true"))
                if rest[1] == "U" and rest[6:] == ["true"]:
                    self.hidden.append(value(rest[3]))
                    self.local[int(rest[0])].add(rest[2])
            elif kind == "order":
                self.rank, self.start = value(rest[0]), value(rest[1])
                self.read_until, self.lld, self.skip_backward = (flag == "1" for flag in rest[2:])
            elif kind == "table":
                self.guards, self.plain, self.filtered = map(int, rest)
            elif kind == "chosen":
                self.chosen = [*filter(None, rest[0].split(","))]
            elif kind == "shadow":
                self.shadows[int(rest[0])] = value(rest[1])
            elif kind == "visits":
                listed = rest[0].removeprefix("Some([").removesuffix("])")
                self.visits = [visit(part.strip(", ") + "}") for part in listed.split("}") if part.strip(", ")]
            elif kind == "tracker":
                self.tracker = rest
            elif kind == "eager":
                self.eager.append((visit(rest[0]), rest[1], rest[2]))
            elif kind == "live":
                self.live[int(rest[0])] = rest[1] == "1"
            elif kind == "member":
                self.members[int(rest[0])] = (int(rest[1]), int(rest[2]))
            elif kind == "list":
                self.lists[int(rest[0])] = (value(rest[1]), value(rest[2]))
            elif kind in ("entry", "after"):
                key, multi, dup, states, first, real, providers = rest
                row = (multi == "1", dup == "1", value(states), int(first), value(real), value(providers))
                (self.entries if kind == "entry" else self.after)[int(key)] = row
            elif kind == "queue":
                self.queue.append((int(rest[0]), value(rest[1]), value(rest[2]), value(rest[3])))
            elif kind == "selected":
                self.selected.add(int(rest[0]))
            elif kind == "overflow":
                self.chosen.append("turn bounds")
            elif kind == "size":
                self.size = int(rest[0])
            elif kind == "load":
                self.loads.append((int(rest[0]), visit(rest[1])))


LEVEL = {"W": 1, "C": 2, "T": 3}
EVENT = {"U": "StrongReference", "w": "WeakReference", "C": "Common", "W": "WeakDefinition", "T": "StrongDefinition"}


def replay(s, named):
    """Replay LinkResolve.look on the dumped rows, without using picks, queue or load flags.

    For ordinary (non-COMMON) names a member answers any outstanding strong
    reference. Finish the sweep before wrapping around (remainder .gnu).
    """
    definitions, wanted, loaded = set(), set(), set()
    order = []

    def read(i):
        loaded.add(i)
        for kind, name, *_ in s.rows[i]:
            if kind in LEVEL:
                definitions.add(name)
                wanted.discard(name)
            elif kind == "U" and name not in definitions:
                wanted.add(name)

    for _, unit in groupby(sorted([*named, *s.members]), key=s.rank.__getitem__):
        shelves = [list(rows) for _, rows in groupby(unit, key=s.start.__getitem__)]
        before = -1
        while before != len(loaded):
            before = len(loaded)
            for shelf in shelves:
                again = True
                while again:
                    again = False
                    for i in shelf:
                        if i in loaded:
                            continue
                        if i not in s.members:
                            read(i)
                        elif any(kind in LEVEL and name in wanted for kind, name, *_ in s.rows[i]):
                            read(i)
                            order.append(i)
                            again = True
    return order


class Places:
    """The places of the inputs, and where a named file lies between a reference and its provider."""

    def __init__(self, s, named, gives):
        self.rank, self.start, self.gives = s.rank, s.start, gives
        self.owners = defaultdict(list)
        for i in named:
            for kind, name, *_ in s.rows[i]:
                if kind in LEVEL and i not in self.owners[name]:
                    self.owners[name].append(i)

    def key(self, i, origin):
        """GNU ld comes from `origin` to the input with the least key first."""
        rank, here = self.rank[i], self.rank[origin]
        if rank == here:
            return (0 if i >= origin or self.start[i] == self.start[origin] else 1), i
        return (2 if rank > here else 3), i

    def pick(self, name, origin):
        """The provider: the next one in the same archive, or the first on the way."""
        later = [i for i in self.gives[name] if i > origin and self.start[i] == self.start[origin]]
        return later[0] if later else min(self.gives[name], key=lambda i: self.key(i, origin))

    def early(self, name):
        """`Early`: a named file has the name before all archives with it."""
        return bool(self.owners[name]) and (not self.gives[name] or min(self.owners[name]) < min(self.gives[name]))

    def hid(self, name, origin):
        """`Hid`: a named file with the name is read before the scan comes from the member to the provider."""
        if not self.owners[name]:
            return False
        pick = self.pick(name, origin)
        return self.rank[pick] < self.rank[origin] or any(
            file < origin or self.key(file, origin) < self.key(pick, origin) for file in self.owners[name])

    def met(self, name, origin):
        """`Met`: a named file with the name is read when the reference of the named file `origin` has its turn."""
        pick = self.pick(name, origin)
        again = self.rank[pick] == self.rank[origin] and pick < origin
        return any(self.rank[file] < self.rank[pick] or self.rank[file] == self.rank[pick] and (again or file < pick)
                   for file in self.owners[name])


def failures(s):
    """Failed checks on a dump, including the independent selection comparison."""
    bad = list(s.chosen)

    def test(holds, name):
        if not holds and name not in bad:
            bad.append(name)
    named, lazy = [i for i in s.files if i not in s.left], sorted(s.members)
    test(not s.guards and not s.plain, "default version")
    test(not s.read_until, "plugin")
    test(not s.lld, "the order of lld")
    test(sorted([*named, *lazy, *s.left]) == list(range(len(s.rank))), "inputs")
    test(not any(row[4] for rows in s.rows.values() for row in rows), "renamed")
    # `Archives`: which names have an entry, and which members have a name.
    entry, gives = {}, defaultdict(list)
    for i in lazy:
        count, resolved = s.members[i]
        test(count == resolved == len(s.rows[i]), "rows")
        for kind, name, key, _, _ in s.rows[i]:
            if key is not None:
                test(entry.setdefault(name, key) == key, "one entry for a name")
            if kind in LEVEL and i not in gives[name]:
                gives[name].append(i)
    test(len(set(entry.values())) == len(entry), "distinct")
    test(set(entry.values()) == s.entries.keys() and all(key > 0 for key in s.entries), "entry labels")
    test(all(name in entry for name in gives if gives[name]), "missing")
    # `Inputs.rows`: Bald takes the entry of a reference away only if a named file hides it, and it does so for each loaded member (`used`).
    places = Places(s, named, gives)
    state = {name_: max(s.entries[key][2]) for name_, key in entry.items() if key in s.entries}
    for i in lazy:
        for kind, name, key, pick, _ in s.rows[i]:
            if kind == "w" or name not in entry:
                continue
            if key is None:
                test(kind == "U" and gives[name] and places.hid(name, i), "reference without an entry")
            elif kind == "U" and gives[name]:
                # The table has the first of several members with the name in one archive. The scan goes to the next one (`Later`).
                test(pick == min(gives[name], key=lambda j: places.key(j, i)), "provider of a reference")
                test(i not in s.selected or state.get(name, 0) > 0 or not places.hid(name, i), "hidden by a named file")
    for i in named:
        test(all(key == entry.get(name) for kind, name, key, _, _ in s.rows[i] if kind == "U"), "entry of a named file")
    # `Built`: the providers of a name, one for each archive.
    name_of = {key: name for name, key in entry.items()}
    for key, (multi, dup, _, first, _, providers) in s.entries.items():
        have = gives[name_of[key]]
        heads = {min(i for i in have if s.start[i] == start) for start in {s.start[i] for i in have}}
        if multi:
            test(providers and {one for one, _ in providers} == heads, "listed")
        else:
            test(heads == {first}, "listed")
        test(have and first <= min(have), "least")
        test(dup or len(have) == len({s.start[i] for i in have}), "twins")
    # The members of an archive are numbered in a row, and the order is that of the command.
    n = len(s.rank)
    test(len(s.start) == n and all(s.start[i] <= i for i in range(n)), "rowed")
    test(all(s.start[i] in (i, s.start[i - 1]) for i in range(1, n)) and s.start[:1] in ([], [0]), "rowed")
    test(all(s.rank[i] <= s.rank[i + 1] for i in range(n - 1)), "rank order")
    test(all(s.rank[i] == s.rank[s.start[i]] for i in range(n)), "archive in one unit")
    # `plain`: no COMMON symbol.
    test(not any(kind == "C" for i in named for kind, *_ in s.rows[i]), "COMMON in a named file")
    test(not any(kind == "C" for i in lazy for kind, *_ in s.rows[i]), "COMMON in a member")
    early = {name for name in places.owners if places.early(name)}
    # `Shades`: what `note_group_shadow` wrote down.
    grouped = {s.rank[i] for i in lazy}
    needed = {name for i in s.selected.intersection(lazy) for kind, name, *_ in s.rows[i] if kind == "U"}
    for key, files in s.shadows.items():
        test(key not in name_of or all(file < 0 or file in places.owners[name_of[key]] for file in files), "group_shadows")
    for name, files in places.owners.items():
        late = [file for file in files if s.rank[file] in grouped] if name in needed and name in entry and name not in early else []
        if late:
            test(0 <= s.shadows.get(entry[name], [-1])[0] <= min(late), "file without a group shadow")
    for i in lazy:
        for name in s.local[i]:
            first = s.shadows.get(entry.get(name))
            test(not first or first[0] == first[1], "group shadow of a hidden reference")
    # `At`: the bytes of the table before and after.
    # `told` are the definitions that the table has at the start. The others are read later, or their library may be left out (`Named`).
    def strength(i, kind):
        # GNU seed inputs use Definition::Weak for shared definitions. Eager events still say StrongDefinition. Exports.gives
        # only requires Provides, so model the library with weak definitions.
        return LEVEL["W"] if i in s.libraries and kind == "T" else LEVEL.get(kind, 0)

    levels, added = defaultdict(set), defaultdict(int)
    for i in named:
        for kind, name, *_ in s.rows[i]:
            levels[name].add(strength(i, kind))
    for i, _ in s.loads:
        for kind, name, *_ in s.rows[i]:
            added[name] = max(added[name], strength(i, kind))
    for key, row in s.entries.items():
        name, now = name_of[key], max(row[2])
        test(now == 0 or now in levels[name] and name in early, "bytes at the start")
        test(key in s.after and max(s.after[key][2]) == max(now, added[name]), "bytes at the end")
    test(not any(s.live[i] for i in lazy), "nothing loaded")
    # `writes`, `rows`: the prepared lists.
    for i, (definitions, references) in s.lists.items():
        rows = s.rows[i]
        test(references == [at for at, row in enumerate(rows) if row[0] in "UC"], "listed references")
        many = {(row[2], LEVEL[row[0]]) for row in rows if row[0] in LEVEL}
        test({tuple(pair) for pair in definitions} == many, "listed definitions")
    # The start of the scan.
    test(s.visits == [(s.rank[i], 0, s.start[i]) for i in range(n)], "visits")
    # Reads quantifies over every member, even one that was never loaded.
    # Unshared requires zero in the shared byte regardless of the regular byte.
    def unshared(key):
        return key in s.entries and s.entries[key][2][1] == 0

    test(all(unshared(key) for key in s.hidden if key is not None), "hidden reference")
    test(s.entries.keys() == s.after.keys() and all((row[2][1] == 0) == (s.after[k][2][1] == 0)
                                                   for k, row in s.entries.items()), "shared state")
    asked = set()
    refs = {i: {name: (key, pick) for kind, name, key, pick, _ in s.rows[i] if kind == "U"} for i in [*named, *lazy]}
    for key, member, file, (upgrade, after, group, blocked, expression, first, last, local) in s.queue:
        name = name_of.get(key)
        test(not local or unshared(key), "hidden reference")
        test(not upgrade and not blocked and not expression and not first and not last, "kind of a queued reference")
        test(file in named and name in refs.get(file, {}) and name not in early and not places.met(name, file), "seed")
        if file in named and name in refs[file]:
            pick = refs[file][name][1]
            test(member == pick, "member of a seed")
            test(bool(after) == (pick < file) and bool(group) == (s.rank[pick] == s.rank[file] and pick < file), "place of a seed")
        test(not after or group, "late reference")
        asked.add((file, name))
    for i in named:
        for name, (key, pick) in refs[i].items():
            if key is not None and gives[name] and name not in early and not places.met(name, i) and s.rank[i] <= s.rank[pick]:
                test((i, name) in asked, "cover")
    # `onward`: no open reference of a loaded member leads back.
    live = {name for name, level in state.items() if level}
    for i, _ in s.loads:
        live |= {name for kind, name, *_ in s.rows[i] if kind in LEVEL}
        for name, (key, pick) in refs[i].items():
            later = [j for j in gives[name] if j > i and s.start[j] == s.start[i]]
            if name not in live and key is not None and gives[name] and not later:
                test(s.rank[i] <= s.rank[pick], "reference that leads back")
    test(len(s.queue) <= s.size <= 2**32, "size")
    loads = [i for i, _ in s.loads]
    test(len(loads) == len(set(loads)) and set(loads) == s.selected.intersection(lazy), "selected members")
    if not any(kind == "C" or renamed for rows in s.rows.values() for kind, _, _, _, renamed in rows):
        expected = replay(s, named)
        test(set(loads) == set(expected), "replay members")
        test(loads == expected, "replay order")
    else:
        bad.append("replay skipped")
    # The tracker.
    if s.tracker[0] == "All":
        test(s.tracker[2:] == ["0", "0", "true"], "fresh tracker")
        # `Settled`: a name of the command line alone loads nothing.
        for root in filter(None, s.tracker[1].split(",")):
            name, flags = root.split(":")
            test(flags == "1", "fresh tracker")
            test(name in early or not gives[name], "root in an archive")
        want = [((s.rank[i], 0, s.start[i]), name, EVENT[kind]) for i in sorted(named, key=lambda i: (s.rank[i], s.start[i]))
                for kind, name, *_ in s.rows[i]]
        test(s.eager == want, "eager list")
    else:
        test(s.tracker[0] == "Inactive", f"tracker {s.tracker[0]}")
    return bad


def run(root, full, home):
    """Make a link. Return what the last scan did not meet, or None if there was no scan."""
    home.mkdir()
    said, user = home / "said", Path.home()
    env = {**os.environ, "BALD_CACHE": "0", "HOME": str(home), "SCAN_ASSUMPTIONS": str(said),
           "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", str(user / ".rustup")),
           "CARGO_HOME": os.environ.get("CARGO_HOME", str(user / ".cargo"))}
    done = subprocess.run(full, cwd=root, capture_output=True, text=True, env=env)
    if not done.returncode and not said.with_name("said.called").exists():
        raise RuntimeError(f"compiler bypassed the GNU wrapper: {full}")
    text = said.read_text() if said.exists() else None
    if done.returncode or text is None:
        return done, None, None
    dynamic = subprocess.run(["readelf", "-dW", home / "out"], capture_output=True, check=True).stdout
    needed = {line.split(b"[")[1].split(b"]")[0] for line in dynamic.splitlines() if b"(NEEDED)" in line}
    scan = Scan(text, needed)
    return done, scan, failures(scan), bool(said.with_name("said.skips").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--all", action="store_true", help="also show each compiler command and its result")
    parser.add_argument("--bald", type=Path, help="a Bald that this script compiled before")
    parser.add_argument("--target-dir", type=Path, help="where Cargo builds (default: a temporary directory)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        bald = args.bald
        if not bald:
            tree = root / "tree"
            subprocess.run(["git", "worktree", "add", "--quiet", "--detach", tree, "HEAD"], cwd=ROOT, check=True)
            try:
                bald = build(tree, args.target_dir.resolve() if args.target_dir else root / "target")
            finally:
                subprocess.run(["git", "worktree", "remove", "--force", tree], cwd=ROOT, check=True)
        for file, text in {**HOSTED, **FREE}.items():
            (root / file).write_text(text)
        make_archives(root)
        (root / "tools").mkdir()
        (root / "tools/ld").write_text(f'#!/bin/sh\n: > "$SCAN_ASSUMPTIONS.called" || exit 1\nexec "{bald.resolve()}" --flavor ld.bfd "$@"\n')
        (root / "tools/ld").chmod(0o755)

        def link(job):
            number, (kind, _, command) = job
            tools, home = f"-B{root / 'tools'}", root / f"link{number}"
            done, scan, *found = run(root, [*command[:-1], f"-Clink-arg={tools}" if command[0] == "rustc" else tools, "-o",
                                            home / "out", command[-1]], home)
            shutil.rmtree(home)
            if done.returncode:
                raise SystemExit(f"{' '.join(map(str, command))}\n{done.stderr}")
            result = "no scan"
            if scan:
                bad, skips = found
                text = ", ".join(bad) or "checks passed"
                result = f"{scan.tracker[0]}, {'loads members' if scan.loads else 'loads none'}{', skips a pass' if skips else ''}: {text}"
            if args.all:
                print(f"{number} {kind} {' '.join(command)}: {result}", flush=True)
            return kind, result
        with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 4)) as pool:
            rows = Counter(pool.map(link, enumerate(commands())))
    for (kind, text), count in rows.most_common():
        print(f"{count:4} {kind}: {text}")


if __name__ == "__main__":
    main()

"""Record the movement state at the entry, service and success boundaries."""

from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

START = '''
        let observed_names = |names: &FxHashSet<Vec<u8>>| {
            let mut words = names.iter().map(|s| String::from_utf8_lossy(s).into_owned()).collect::<Vec<_>>();
            words.sort();
            words.join(" ")
        };
        let observed_changed = |phase: &str, v: &[Changed<'_>]| {
            eprintln!("BALD_ROUND {phase} {}", v.iter().map(|c|
                format!("{}:{}:{}", c.key, c.object.elf.data.len(), u8::from(c.old.present.is_none()))
            ).collect::<Vec<_>>().join(" "));
        };
        eprintln!("BALD_ROUND begin {} {} {} {} {} {} {}", self.rounds, image.elf.data.len(),
            u8::from(bald_elf_replace_budget::rustc(shelf.loaded)), u8::from(ordinary),
            u8::from(image.elf.header.machine == bald_elf_types::EM_X86_64),
            u8::from(image.pie), u8::from(image.dynamic.is_some()));
        observed_changed("before", changed);
        eprintln!("BALD_ROUND prior {}", observed_names(&self.names));
        eprintln!("BALD_ROUND required {}", observed_names(required));
        match &request {
            Movement::Addresses(keys) => eprintln!("BALD_ROUND addresses {}", keys.iter()
                .map(|k| String::from_utf8_lossy(k).into_owned()).collect::<Vec<_>>().join(" ")),
            Movement::Promote(k) => eprintln!("BALD_ROUND promote {}", String::from_utf8_lossy(k)),
        }
'''

USERS = '''
    eprintln!("BALD_ROUND users {}", users.iter().map(|(key,data)|
        format!("{}:{}", key, data.len())
    ).collect::<Vec<_>>().join(" "));
'''


def instrument(source: str) -> str:
    def insert(anchor, extra, before=False):
        nonlocal source
        if source.count(anchor) != 1:
            raise ValueError(f"missing unique movement anchor {anchor!r}")
        at = source.index(anchor) + (0 if before else len(anchor))
        source = source[:at] + extra + source[at:]

    insert("        if self.rounds == 3 {", START, before=True)
    insert("self.names.extend(names);",
           '\n        eprintln!("BALD_ROUND accumulated {}", observed_names(&self.names));')
    insert("changed, shelf, tables, &self.names)",
           '.inspect_err(|_| eprintln!("BALD_ROUND failure"))')
    insert("self.rounds += 1;", '''
        observed_changed("after", changed);
        eprintln!("BALD_ROUND done {}", self.rounds);
''')
    insert('an input that may read it is unreadable")?;', USERS)
    insert("    if reached > most {", '    eprintln!("BALD_ROUND objects {reached} {most}");\n', before=True)
    insert("let rustc = bald_elf_replace_budget::rustc(loaded);", '''
    if what == "what moves" {
        eprintln!("BALD_ROUND bytes {} {}", bytes,
            PRODUCTION.replace_sooner_bytes(image.elf.data.len() as u64, rustc));
    }
''')
    return source


def check(work: Path, rows: list[str], objects: list[str], changed: list[str], *,
          prior_size: int, moved: list[str] | None = None) -> int:
    """Compare one successful invocation's entire movement sequence with Lean."""
    events = [line.removeprefix("BALD_ROUND ").strip() for line in rows if line.startswith("BALD_ROUND ")]
    result = subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", HERE / "LinkRoundsReplay.lean",
         work.resolve(), str(prior_size), *objects, ":", *changed, ":", *(moved or [])],
        input="\n".join(events) + "\n", text=True, check=True, stdout=subprocess.PIPE,
    )
    return int(result.stdout.strip())

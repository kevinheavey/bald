use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_live_state::LiveSections;
use bald_ragged_table::RaggedTable;
use std::io::Write;
use std::process::Command;

fn report(objects: &[MachoObject], live: &LiveSections, wanted: &[String]) -> String {
    let mut out = Vec::new();
    bald_macho_why_live::report(objects, live, wanted, &mut out).unwrap();
    String::from_utf8(out).unwrap()
}

/// LLD 23's Mach-O `-why_live` takes glob patterns
/// (`config->whyLive` is a `SymbolPatterns`): `-dead_strip -why_live '_l*'`
/// prints the chain of every live symbol starting with `_l`.
#[test]
fn why_live_values_are_glob_patterns() {
    if !Command::new("clang").arg("--version").output().is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: no clang");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    std::fs::write(
        temp.path().join("w.s"),
        ".globl _leaf, _lead, _other\n.section __TEXT,__a,regular,pure_instructions\n_leaf: ret\n\
         .section __TEXT,__b,regular,pure_instructions\n_lead: ret\n\
         .section __TEXT,__c,regular,pure_instructions\n_other: ret\n",
    )
    .unwrap();
    let status = Command::new("clang")
        .args(["-target", "arm64-apple-macos11", "-c", "w.s", "-o", "w.o"])
        .current_dir(temp.path())
        .status()
        .unwrap();
    assert!(status.success());
    let bytes = std::fs::read(temp.path().join("w.o")).unwrap();
    let object = bald_macho_input::parse_bytes("w.o".into(), &bytes).unwrap();
    let objects = [object];
    let rows: Vec<Vec<bool>> = objects.iter().map(|object| vec![true; object.sections.len()]).collect();
    let live = LiveSections::from_rows(&rows);
    let text = report(&objects, &live, &["_le*".to_string()]);
    assert!(text.contains("_leaf from") && text.contains("_lead from"), "{text}");
    assert!(!text.contains("_other"), "{text}");
    assert_eq!(report(&objects, &live, &["_other".to_string()]).lines().count(), 1);
}

/// The report was once built in memory: a glob that matches the functions of a
/// large program made gigabytes of it.
#[test]
fn long_reports_are_written_as_they_are_made() {
    #[derive(Default)]
    struct Longest {
        written: usize,
        longest: usize,
    }
    impl Write for Longest {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.written += bytes.len();
            self.longest = self.longest.max(bytes.len());
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    const SECTIONS: usize = 200;
    if !Command::new("clang").arg("--version").output().is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: no clang");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let source: String = (0..SECTIONS)
        .map(|i| format!(".section __TEXT,__s{i}\n.globl _f{i}\n_l{i}: _f{i}: _g{i}: .long 0\n"))
        .collect();
    std::fs::write(temp.path().join("w.s"), source).unwrap();
    let status = Command::new("clang")
        .args(["-target", "arm64-apple-macos11", "-c", "w.s", "-o", "w.o"])
        .current_dir(temp.path())
        .status()
        .unwrap();
    assert!(status.success());
    let bytes = std::fs::read(temp.path().join("w.o")).unwrap();
    let objects = [bald_macho_input::parse_bytes("w.o".into(), &bytes).unwrap()];
    let sections = objects[0].sections.len();
    let atom = |section| AtomId::from_indices_unchecked(0, section);
    // Each section was kept by the one before it.
    let mut live = LiveSections::from_rows(&[vec![true; sections]]);
    live.parents = Some(RaggedTable::from_fn([sections], |_, section| section.checked_sub(1).map(atom)));
    let mut out = Longest::default();
    bald_macho_why_live::report(&objects, &live, &["_*".to_string()], &mut out).unwrap();
    assert!(out.written > 5 << 20 && out.longest < 64 << 10, "{} {}", out.written, out.longest);
    // Every step but the first goes by the atom's first external name.
    let text = report(&objects, &live, &["_l199".to_string()]);
    let labels: Vec<_> = text.lines().map(|line| line.trim_start().split(' ').next().unwrap()).collect();
    let expected: Vec<_> = (0..SECTIONS).rev().map(|i| format!("_{}{i}", if i == 199 { 'l' } else { 'f' })).collect();
    assert!(labels.starts_with(&expected.iter().map(String::as_str).collect::<Vec<_>>()), "{labels:?}");
    assert_eq!(text.lines().nth(3).map(|line| line.len() - line.trim_start().len()), Some(6));
}

/// Many names are found in one pass over the symbols, a few in turn.
#[test]
fn many_names_are_reported_as_a_few_are() {
    use bald_macho_ids::InputSectionId;
    const COUNT: usize = 40;
    let mut strings = Vec::new();
    let mut symbols = Vec::new();
    // Three symbols of each name, one of them in a dead section.
    for index in 0..3 * COUNT {
        let name = format!("_f{}\0", index % COUNT);
        symbols.push(bald_macho_types::Nlist64 {
            n_strx: strings.len() as u32,
            n_type: bald_macho_types::N_SECT,
            n_sect: 1,
            n_desc: 0,
            n_value: 0,
        });
        strings.extend_from_slice(name.as_bytes());
    }
    let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
    (object.data, object.strtab_off, object.strtab_len) = (&strings, 0, strings.len());
    object.sym_sect = (0..symbols.len()).map(|index| InputSectionId::from_usize_unchecked(index / COUNT)).collect();
    object.symbols = symbols;
    object.sections.extend((0..2).flat_map(|_| MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64).sections));
    let objects = [object];
    let live = LiveSections::from_rows(&[vec![true, false, true]]);
    let wanted = ["_f7", "_f3*", "_f7", "_none", "_f35", "_f1", "_f[2-5]", "_f2", "_f39", "_f1", "_f?", "_f12"];
    let wanted = wanted.map(str::to_string);
    let mut expected: Vec<String> = Vec::new();
    for name in &wanted {
        let single = report(&objects, &live, std::slice::from_ref(name));
        let new: Vec<String> = single.lines().map(str::to_string).filter(|line| !expected.contains(line)).collect();
        expected.extend(new);
    }
    let found: Vec<String> = report(&objects, &live, &wanted).lines().map(str::to_string).collect();
    assert_eq!(found, expected);
}

/// An atom goes by its first external name, else by its first name.
#[test]
fn steps_name_atoms_by_their_first_external_symbol() {
    if !Command::new("clang").arg("--version").output().is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: no clang");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let section = |name: &str, body: &str| format!(".section __TEXT,{name},regular,pure_instructions\n{body}: ret\n");
    std::fs::write(
        temp.path().join("n.s"),
        [
            ".globl _shown, _later, _wanted\n",
            &section("__a", "_local: _shown: _later"),
            &section("__b", "_one: _two"),
            &section("__c", "_wanted"),
        ]
        .concat(),
    )
    .unwrap();
    let status = Command::new("clang")
        .args(["-target", "arm64-apple-macos11", "-c", "n.s", "-o", "n.o"])
        .current_dir(temp.path())
        .status()
        .unwrap();
    assert!(status.success());
    let bytes = std::fs::read(temp.path().join("n.o")).unwrap();
    let objects = [bald_macho_input::parse_bytes("n.o".into(), &bytes).unwrap()];
    let atom_of = |name: &[u8]| {
        let index = objects[0].symbols.iter().position(|symbol| objects[0].sym_name(symbol) == name).unwrap();
        bald_macho_ids::AtomId::from_indices_unchecked(0, objects[0].sym_sect[index].index())
    };
    let sections = objects[0].sections.len();
    let mut live = LiveSections::from_rows(&[vec![true; sections]]);
    let mut parents = vec![None; sections];
    parents[atom_of(b"_wanted").section().index()] = Some(atom_of(b"_one"));
    parents[atom_of(b"_one").section().index()] = Some(atom_of(b"_local"));
    live.parents = Some(bald_ragged_table::RaggedTable::from_fn([sections], |_, atom| parents[atom]));
    // Clang adds labels of its own, so search for each expected name.
    let known = |atom: bald_macho_ids::AtomId| {
        let named = |external: bool| {
            (objects[0].symbols.iter().zip(&objects[0].sym_sect)).find_map(|(symbol, section)| {
                let wanted = symbol.is_defined_sect() && *section == atom.section() && symbol.is_ext() == external;
                wanted.then(|| String::from_utf8_lossy(objects[0].sym_name(symbol)))
            })
        };
        named(true).or_else(|| named(false)).unwrap()
    };
    let (middle, root) = (known(atom_of(b"_one")), known(atom_of(b"_local")));
    assert!(["_shown", "_later"].contains(&root.as_ref()), "{root}");
    assert_eq!(
        report(&objects, &live, &["_wanted".to_string()]),
        format!("_wanted from n.o\n  {middle} from n.o\n    {root} from n.o\n")
    );
}

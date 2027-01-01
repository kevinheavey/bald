"""Build the selected Huffman table generator, exact fixed arrays and private table probes."""
from pathlib import Path
import shutil

import inflate_check
from section_source import checked, once
from shard_release import section

CASE = Path(__file__).with_name("inflate_tables")
BUDGET = CASE.with_name("inflate_budget")
HASHES = {
    "inftrees.rs": "156c3628ec9294446aaac5f87cd6b3aa2607bcf0277053ca4bcdde5004a5c03d",
    "inffixed_tbl.rs": "eb1ed1927ca07b61fe30ae8461ce62e7da28c595416e687a26db57c8eac8f4a1",
}


def validate(src):
    for file, digest in HASHES.items():
        checked(src / "inflate" / file, digest)


def additions():
    return {"lib.rs": "pub use self::inflate::inspect;\n", "inflate.rs": (CASE / "inspect.rs").read_text()}


def declarations(src):
    lib = (src / "lib.rs").read_text()
    pos = lib.index("pub(crate) struct Code {")
    limits = section(lib, "pub(crate) const ENOUGH_LENS:", "\n\n")
    fields = lib[lib.rindex("#[derive", 0, pos):lib.index("\n}", pos) + 2]
    return limits + "\n" + fields


def code(src):
    return """#![dialect(Rust)]
#![targets("x86_64-linux")]
""" + declarations(src) + """
mod inflate {
    mod inffixed_tbl;
    mod inftrees;
    use super::Code;
    use self::inftrees::{inflate_table, CodeType, InflateTable};
""" + additions()["inflate.rs"] + "}\n" + additions()["lib.rs"]


def files(project, src):
    # Keep both upstream files byte-identical, including all three tests.
    validate(src)
    folder = project / "src/inflate"
    folder.mkdir(parents=True)
    for file in HASHES:
        shutil.copyfile(src / "inflate" / file, folder / file)


def stage(root, src):
    project = root / CASE.name
    files(project, src)
    (project / "src/lib.rt").write_text(code(src))
    (project / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library", "rattle_test")\n'
        'rattle_library(name="inflate_tables", crate_edition="2021", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"], visibility=["//visibility:public"])\n'
        'rattle_test(name="check", crate=":inflate_tables", proved=True, o3=True, fallback=False)\n')

    inflate_check.library(root, BUDGET, (BUDGET / "lib.rt").read_text())
    inflate_check.client(root, "tables", CASE / "client.rs", (CASE.name, BUDGET.name), CASE / "driver")
    main = root / "tables/src/main.rs"
    main.write_text(once(main.read_text(), "        inspect(kind, bits, &lens, &mut out);\n",
                         (CASE / "verify.rs.in").read_text()))

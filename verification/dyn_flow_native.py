"""Compare dynamic relocation writer replay with the production Rust writers."""

from pathlib import Path
import subprocess
import tempfile

from proof_mir import ROOT, check


DEST = ROOT / "verification" / "DynFlowReplay.lean"


def build(tmp):
    from link_probe import build_probe
    binary = tmp / "dyn_flow_probe"
    build_probe(DEST.with_name("dyn_flow_probe.rs"), binary, {
        "bald_output_dyn_records", "bald_output_dyn_relocs", "bald_par", "bald_input_types", "bald_input_name", "bald_resolve_types",
        "bald_got_key", "bald_got_types", "bald_layout_types", "bald_elf_types", "bald_tlsdesc_types",
        "bald_layout_merge_types", "bald_address_domains", "bald_output_section_bits", "bald_parallel_write",
    })
    return subprocess.check_output([binary], text=True)


def main():
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        replay = subprocess.check_output(["lean", "-DwarningAsError=true", "--run",
                                          DEST], text=True)
        real = build(tmp)
        check(len(real.splitlines()) == 115, "writer probe coverage")
        for expected, actual in zip(replay.splitlines(), real.splitlines(), strict=True):
            check(expected == actual, ("writer replay mismatch", actual.split()[:2]))
        print("Compared 115 native dynamic writer executions with Lean replay.")


if __name__ == "__main__":
    main()

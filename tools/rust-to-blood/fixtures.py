#!/usr/bin/env python3
"""Check the translator on the small crates in fixtures/.

Each of them holds a case that was once translated wrongly. The tests must pass
in both languages, and the translator must report exactly the functions below.
"""
import re
import shutil
import sys
import tempfile
from pathlib import Path

from check import ENV, HERE, blood_check, run, rust_binaries
from mutants import verdicts

# Each would give a value that can change a second owner, or miss a `Clone` written by hand.
OWNERS = "direct by_name by_path vector holder many holders extended from_slice joined owned resized tail found chained boxed derived_list derived_unwrapped lent_tree owned_tree".split()
# Each could show the order of a hash table or heap.
ORDER = "takes takes_deep ties loose unsorted early found looped pushes counts cells deep_cells prints numbered some read_first sometimes lent picky turns last_wins heap_list heap_first given chained".split()
# Each could write to a wrong place, or leaves that to its caller.
PLACES = "a_field_first both chosen chosen_itself chosen_look either exchanged found_in given in_a_loop kept last_of named_by_a_pattern of_pair of_two one_after_the_other out_of_an_arm pushed put_in replaced swapped taken_apart without".split()
REPORTED = {"freed": ["in_a_loop"], "lazy_split": [], "ranges": [], "quotes": [], "errors": [], "files": [], "left": ["mixed"], "array_keys": ["lowest", "entered", "after", "printed"], "lent": [], "lent_field": [], "beside": [], "found": [], "entries": [], "behind": [], "asked": [], "processes": [], "shared": [], "once": ["nested", "with_index", "compared", "shown", "on_a_thread", "changed"], "owners": OWNERS, "uncalled": ["generic", "takes_closure", "lends"], "merged": [], "gaps": ["every_char", "held_last", "crossed", "a_reference_in_a_map"], "collections": [], "looked_up": [], "order": ORDER, "kept": [], "stored": ["old_view"], "parts": ["none", "tree"], "hooks": ["signed", "each"], "threads": ["beside", "run", "run", "size_not_known", "named", "caught", "shared"], "compared": [], "units": ["shown", "a_fixed_order", "early", "from_second"], "wide": [], "hashes": ["a_map_by_text", "found_by_text_only", "changed_and_added", "nested"], "lending": ["put_back", "tool"], "guards": [], "times": [], "functions": ["chosen", "choice"], "searched": ["early"], "twins": ["keyed", "counted", "changed"], "rows": ["given_away", "rows_twice", "rows_sometimes", "rows_with_more", "given", "pushed", "collected", "replaced"], "fallible": ["early", "converted"], "perhaps": [], "parallel": ["some_even", "float_sum", "thread", "in_section", "held", "pooled", "pieces"], "locks": ["a_reference_in_it", "a_guard_that_moves"], "scopes": ["order_in_a_list", "looks_at_the_sum", "two_kinds", "uses_the_old_value", "prints", "prints", "takes_a_value", "changes_a_variable", "joined_sometimes", "failure_looked_at", "starts", "scope_given_away"], "maps": ["written", "gathered", "last", "owners"], "names": [], "turned": [], "lazy": [], "records": ["size_hint"], "bytes": [], "pods": [], "flow": [], "marks": ["chained", "numbered", "counted", "loose"], "copies": [], "dynamic": [], "boxed": [], "sole": ["two_owners"], "retained": ["in_a_loop", "in_an_iterator", "address", "a_cell", "hashed", "shared"], "cells": ["matched", "locks_in_else", "locks_on_the_right"], "buffered": [], "readers": ["room", "shrunk"], "keys": ["hash"], "messages": ["padded"], "routes": [], "searches": [], "unmade": ["anonymous"], "tables": ["listed", "counted"], "plain": ["aligned"], "crates": [], "unordered": ["lent", "mixed", "peeked", "stops", "last", "less", "counted", "by_size"], "carried": ["chosen", "either", "commands", "sooner"], "kept_alive": [], "packed": [], "short": ["with_lengths", "starts_at"], "expressions": ["either", "either_within"], "objects": [], "once_refs": ["looks_into_itself", "count", "names"], "asks": [], "kinds": ["shown"], "sharded": [], "unreached": [], "small": [], "ref_cells": ["nested", "otherwise"], "clones": ["held"], "patterns": [], "places": ["alone", "begins_at", "of_a_cow"], "shards": ["elsewhere"], "slots": ["into_mut", "part", "same_place", "same_or_other"], "effects": [], "changing": ["swapped", "zipped"], "alike": [], "borrows": ["own_match", "if_let_here"], "edges": ["listed", "of_a_deque"], "eager": ["before_else", "or_return", "restarted", "compared"], "stored_fns": ["add_job", "lazy"], "later": ["halved"], "cells_twice": [], "passed_on": ["shown", "new", "noticed", "noticed_default", "is_made", "is_noted", "first_name", "see", "parts", "begun", "filled"], "owned_part": ["changed"], "ended": ["bound", "later", "zip_summed", "skipped_from_the_back", "skipped_all", "summed_behind_peekable", "fused", "chained", "unfinished", "unfinished_too"], "callers": ["refused", "lends", "generic"], "copied_rows": [], "kept_iters": ["counted"], "kept_slices": [], "own_items": [], "two_ways": ["next", "counted", "asked", "made", "next"], "lent_enum": ["chosen"], "thread_files": ["sum"], "resumed": ["or_zero"], "kept_views": [], "checked_branch": [], "temporary": [], "weak": ["made", "counted", "same", "changed", "options", "options"], "deeper": [], "deeper_places": PLACES, "image": ["parts"], "copied": ["part_of_more", "through_a_part"], "cell_enums": [], "kept_tables": [], "first_use": [], "called_from": [], "pointers": [], "receivers": [], "waits": [], "demangled": [], "found_pairs": [], "disjoint": ["views", "three"], "ways": ["later", "defaults", "twice"], "perhaps_fields": ["stops", "picks", "by_reference"], "released": ["whole_pair", "sometimes"], "chosen_pairs": ["both", "passed"], "tied": [], "function_parts": [], "given_closures": ["any"], "own_parts": [], "weak_ones": ["lent"], "by_their_names": [], "lazy_statics": ["most", "counted", "changed", "asks"], "some_ways": ["seen_after"], "children": ["first"]}
# The functions of `callers_dep` that `check.py` counts, though all their callers are refused or written out.
CALLED = ["behind", "first", "last", "twice"]
# The crates that `merged` and `callers` depend on, and what their build sets.
SETTINGS = {"merged_dep": (["on"], {"CARGO_PKG_VERSION": "1.2"}), "callers_dep": ([], {})}


def dependency(directory, name):
    """Build a dependency for Rust; the arguments for rustc and the translator."""
    source, (features, env) = HERE / "fixtures" / name, SETTINGS[name]
    cfgs = [f'--cfg=feature="{f}"' for f in features]
    library = Path(directory) / f"lib{name}.rlib"
    flags = ["--edition=2024", "--crate-type=rlib", "-Awarnings", f"--crate-name={name}"]
    done = run(["rustc", *flags, *cfgs, source / "src/lib.rs", "-o", library], env=ENV | env, cwd=HERE)
    if done.returncode:
        sys.exit(done.stderr)
    settings = [a for f in features for a in ("--feature", f)] + [a for k, v in env.items() for a in ("--env", f"{k}={v}")]
    return [f"--extern={name}={library}"], ["--merge", source, *settings]


def named_at(places):
    """The names of the functions at these places."""
    lines = [Path(path).read_text().splitlines()[int(line) - 1] for path, line in (p.rsplit(":", 1) for p in places)]
    return sorted(re.search(r"fn (\w+)", line)[1] for line in lines)


def main():
    built = run(["cargo", "build", "--release"], 1200, cwd=HERE, env=ENV | {"CARGO_INCREMENTAL": "0"})
    if built.returncode:
        sys.exit(built.stderr)
    failed = False
    for name, expected in REPORTED.items():
        if sys.argv[1:] and name not in sys.argv[1:]:
            continue
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / name
            shutil.copytree(HERE / "fixtures" / name, root)
            more = (), ()
            if name in ("merged", "callers"):
                more = dependency(directory, f"{name}_dep")
            if name in ("errors", "asked"):
                anyhow = next(a for a in rust_binaries(["bald-error-core"])[1]["bald-error-core"] if a.startswith("anyhow="))
                more = [["--extern", anyhow]] * 2
            if name == "retained":
                # A crate that depends on nothing but the storage.
                _, tool, rust = rust_binaries(["bald-merge-radix"])
                more = rust["bald-merge-radix"][0], tool["bald-merge-radix"]
            if name == "shards":
                _, tool, rust = rust_binaries(["bald-resolve-names"])
                more = rust["bald-resolve-names"][0], tool["bald-resolve-names"]
            if name == "image":
                _, tool, rust = rust_binaries(["bald-pdb-dbi"])
                more = rust["bald-pdb-dbi"][0], tool["bald-pdb-dbi"]
            if name == "short":
                crates = ["bald-input-section-classify", "bald-layout-merge-types"]
                _, tool, rust = rust_binaries(crates)
                # It is not a direct dependency of the first.
                own = next(a for a in rust[crates[1]][0] if a.startswith("bald_global_name="))
                more = [*rust[crates[0]][0], "--extern", own], tool[crates[0]]
            if name == "passed_on":
                # Some of its dependencies are only those of others.
                others = {"bald-layout-types": "bald_layout_merge_types=", "bald-output-stage": "bald_output_reservation=", "bald-layout-merge-types": "bald_parallel_write="}
                _, tool, rust = rust_binaries(["bald-input-load", *others])
                own = [a for crate, of in others.items() for a in rust[crate][0] if a.startswith(of)]
                more = [*rust["bald-input-load"][0], *(x for a in own for x in ("--extern", a))], tool["bald-input-load"]
            externs = {"demangled": ("bald-demangle bald-pdb-model", "rustc_demangle=", "crc32fast="), "found_pairs": ("bald-layout-script-types", "rustc_hash=", "hashbrown="), "temporary": ("bald-file-ranges", "tempfile="), "cells": ("bald-par", "rayon="), "parallel": ("bald-par", "rayon="), "hashes": ("bald-layout-script-types", "rustc_hash=", "hashbrown="), "wide": ("bald-input-fingerprint-branches", "twox_hash="), "processes": ("bald-file-ranges", "tempfile="), "guards": ("bald-file-ranges", "tempfile="), "units": ("bald-file-ranges", "tempfile="), "times": ("bald-file-ranges", "tempfile="), "names": ("bald-file-ranges", "tempfile="), "turned": ("bald-file-ranges", "tempfile="), "copies": ("bald-file-ranges", "tempfile="), "buffered": ("bald-file-ranges", "tempfile="), "bytes": ("bald-coff-archive", "bstr=", "memchr="), "pods": ("bald-macho-types", "bytemuck="), "maps": ("bald-cache-path-policy", "memmap2=", "tempfile="), "patterns": ("bald-symbol-pattern", "aho_corasick=", "bstr="), "crates": ("bald-coff-archive bald-cache-codec", "memchr=", "bstr=", "twox_hash="), "plain": ("bald-elf-abi", "bytemuck="), "tables": ("bald-name-table", "hashbrown="), "unordered": ("bald-layout-script-types", "rustc_hash="), "searches": ("bald-coff-archive", "memchr="), "unmade": ("bald-symbol-pattern", "memmap2="), "packed": ("bald-symbol-pattern", "aho_corasick="), "asks": ("bald-args-build-id", "getrandom="), "sharded": ("bald-name-table", "hashbrown="), "thread_files": ("bald-file-ranges", "tempfile=")}
            if name in externs:
                crates, *names = externs[name]
                given = rust_binaries(crates.split())[1]
                wanted = [a for crate in crates.split() for a in given[crate] if a.startswith((*names, "dependency="))]
                more = [[x for a in wanted for x in ("-L" if a.startswith("dependency=") else "--extern", a)]] * 2
            verdict, why = verdicts(root, (1, 4) if expected or name == "merged" else (0,), *more)
            source = (root / "src/lib.rs").read_text().splitlines()
            refused = root / "out/refused.txt"
            lines = re.findall(rf"/{name}/src/lib\.rs:(\d+):", refused.read_text()) if refused.exists() else []
            reported = [re.findall(r"^ *(?:pub )?fn (\w+)", "\n".join(source[: int(line)]), re.M)[-1] for line in lines]
            called = named_at(blood_check(root / "out/callers")[1]) if name == "callers" else CALLED
        good = verdict == "both pass" and sorted(reported) == sorted(expected) and called == CALLED
        failed |= not good
        print(f"{'ok' if good else 'FAILED'}  {name}  {verdict} {why} reported: {reported}")
    sys.exit(failed)


if __name__ == "__main__":
    main()

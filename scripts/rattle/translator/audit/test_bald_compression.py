"""Negative controls for the native decoder, archive and upstream test audits."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

import bald_compression as bald
import native_compression as native
import zstd_tests


def sample_records():
    # Structural tests use synthetic payloads. The full audit independently
    # decodes the bytes returned by the linker clients.
    out = bytearray()
    for size in bald.SIZES:
        for pattern in range(3):
            out += bald.HEADER.pack(size, pattern, int(size >= 131072), int(size >= 65536), 1, 1, 1)
            out += b"abc"
    return out


def archive():
    symbols = [f"method_{i:03}" for i in range(340)]
    bindings = {k: dict(safety="unsafe") for k in symbols[:68]}
    checks = {k: dict(size=1, source="C DWARF and Rust", member="a.o") for k in bindings}
    labels = {f"local_{i}": "b.o" for i in range(4)}
    objects = dict(one="a.o", two="b.o")
    weak = ["ZSTD_trace_compress_begin", "ZSTD_trace_compress_end",
            "ZSTD_trace_decompress_begin", "ZSTD_trace_decompress_end"]
    info = dict(data_objects=objects, internal_code_labels=labels, members_with_debug_info=["a.o"],
                hidden=sorted([*symbols, *objects, *labels]), weak_undefined=weak)
    return dict(inventory=info, bindings=bindings, type_checks=checks, requires_review=True,
                definitions=dict.fromkeys(symbols, "a.o"), unbound_functions=symbols[68:], sha256="0" * 64,
                undefined=["_GLOBAL_OFFSET_TABLE_", "calloc", "free", "malloc", "memcpy", "memmove", "memset"])


class DecoderChecks(unittest.TestCase):
    def test_selected_failure_requires_the_same_sources_and_diagnostic(self):
        spans = [dict(file_name="src/" + name, is_primary=primary, expansion=None,
                      line_start=n, line_end=n, column_start=2, column_end=8, label=name, text=[])
                 for n, (name, primary) in enumerate([("tests.rs", True), ("lib.rs", False), ("lib.rs", True)], 1)]
        err = dict(level="error", code=dict(code="E0425"), message="absent", spans=spans[:1], children=[
            dict(message="found an item that was configured out", spans=spans[1:])])
        target = dict(src_path="/locked/src/lib.rs")
        entry = dict(reason="compiler-message", package_id="safe", target=target, message=err)
        unit = dict(pkg_id="safe", target=target)
        evidence = dict(message="absent", file="tests.rs")
        for name, s in zip(["call", "gate", "definition"], spans, strict=True):
            evidence[name] = dict(line=s["line_start"], column=2, end=8, label=s["label"], text=[])
        zstd_tests.failure([entry], unit, evidence)
        for item in spans:
            for key, value in [("file_name", "/wrong/" + item["file_name"]), ("column_start", 1),
                               ("line_end", 22), ("is_primary", not item["is_primary"]), ("expansion", "macro"),
                               ("text", ["changed"])]:
                old, item[key] = item[key], value
                with self.assertRaises(ValueError):
                    zstd_tests.failure([entry], unit, evidence)
                item[key] = old
        for changed in [[], [entry, entry], [dict(entry, package_id="other")],
                        [dict(entry, message=dict(err, code=dict(code="E0432")))]]:
            with self.assertRaises(ValueError):
                zstd_tests.failure(changed, unit, evidence)

    def test_release_and_test_bindings_cannot_be_mixed(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, staged = root / "src", root / "generated"
            src.mkdir()
            (staged / "src/__ri").mkdir(parents=True)
            for file in (root / "Cargo.lock", root / "Cargo.toml", src / "lib.rs", src / "constants.rs",
                         staged / "src/__ri/0"):
                file.write_bytes(b"source")
            build = staged / "BUILD.bazel"
            definition = 'crate_features = ["std"],\ndeps = ["//library/std","//p/sys"],\ntest_deps = [],\n'
            build.write_text(definition)
            sha = sha256(b"source").hexdigest()
            source = native.tree_hash(src)
            table = dict(checked=["library", "test"], rule="inactive table include", retained_coordinates=True)
            binding = dict(features=["std", "zdict_builder"], selected_features=["std"], crate="zstd_sys",
                           package_id="sys", test_package_id="sys", source_sha256=sha, test_source_sha256=sha)
            test = dict(feature="zdict_builder", test_features=binding["features"], selected_test_status="blocked",
                        diagnostic=dict(code="E0425", test="test_dictionary"))
            graph = dict(supplemental_feature=test, test_binding=binding, dev_names=[],
                         normal_dependencies=["zstd_sys"], package_id="safe", features=["std"],
                         source_sha256=source, cargo_source_sha256=source, manifest_sha256=sha, lock_sha256=sha)
            copies = [dict(source=name, input=n, element="u8") for name, n in
                      [("compress_using_cdict", 1), ("decompress_using_ddict", 1), ("ptr_mut_void", 0)]]
            counts = dict(same_file_library=0, same_file_test_only=0, cross_file_library=0, cross_file_test=7)
            rules = [
                dict(rule="relocate-input", input="lib.rs", output="__ri/0", sha256=sha, source_text_modes=["test"]),
                dict(table, input="constants_experimental.rs"), dict(table, input="constants_seekable.rs"),
                dict(table, rule="include constant aliases", aliases=13, sha256=sha),
                dict(rule="slice and str defaults", test_graph=graph),
                dict(rule="mutable vector pointer forwarding", sites=[dict(references=i) for i in (1, 2)]),
                dict(rule="concrete mutable slice calls", calls=3, copies=copies, unmodified=counts,
                     checked=["library", "test"])]
            entry = dict(transformations=rules, package_id="safe", build_script=dict(cfgs=[], env_keys=[]), test=False)

            def check():
                native.safe_wrapper(entry, src, staged, dict(package_id="sys", label="//p/sys"))

            check()
            for item, key, value in [(binding, "test_source_sha256", "other"), (binding, "test_package_id", "other"),
                                     (test, "selected_test_status", "passed"), (graph, "features", test["test_features"]),
                                     (graph, "manifest_sha256", "stale"), (rules[3], "aliases", 12),
                                     (rules[0], "input", "tests.rs"), (counts, "cross_file_test", 6),
                                     (copies[0], "input", 0)]:
                old, item[key] = item[key], value
                with self.assertRaises(ValueError):
                    check()
                item[key] = old
            for changed in [definition.replace("std", "zdict_builder", 1), definition + "deps = [],\n",
                            definition.replace("//p/sys", "//p/sys_other")]:
                build.write_text(changed)
                with self.assertRaises(ValueError):
                    check()

    def test_only_the_reviewed_linker_functions_are_embedded(self):
        body = bald.client()
        for name, digest in bald.FUNCTIONS.items():
            self.assertEqual(sha256(bald.extract(body, name, digest)).hexdigest(), digest)
        for changed in (body + body, body.replace(b"fn native_zlib(", b"fn native_zlib( ")):
            with self.assertRaises(ValueError):
                bald.extract(changed, "native_zlib", bald.FUNCTIONS["native_zlib"])

    def test_missing_extra_and_inconsistent_results_are_rejected(self):
        sample = sample_records()
        self.assertEqual(len(list(bald.records(sample))), 54)
        for wrong in (sample[:1], sample[:-1], sample + b"x", sample[31:], sample[:-31]):
            with self.assertRaises(ValueError):
                list(bald.records(wrong))
        for field in range(7):
            wrong = bytearray(sample)
            wrong[4 * field] ^= 1
            with self.assertRaises(ValueError):
                list(bald.records(wrong))

    def test_archive_categories_cannot_overlap_or_hide_duplicates(self):
        original = archive()
        self.assertEqual(native.inventory(original, "zstd_sys")["imports"], 68)
        for edit in (lambda a: a["unbound_functions"].__setitem__(1, "method_068"),
                     lambda a: a["unbound_functions"].pop(),
                     lambda a: a["inventory"]["weak_undefined"].__setitem__(2, "ZSTD_trace_compress_end"),
                     lambda a: a["inventory"]["data_objects"].__setitem__("method_113", "b.o"),
                     lambda a: a["inventory"]["hidden"].pop(),
                     lambda a: a["undefined"].append("malloc"),
                     lambda a: a["type_checks"].pop("method_001"),
                     lambda a: a["type_checks"]["method_002"].update(size=0),
                     lambda a: a["definitions"].update(method_002="other.o"),
                     lambda a: a["inventory"]["members_with_debug_info"].clear(),
                     lambda a: a["bindings"]["method_004"].update(safety="safe")):
            changed = deepcopy(original)
            edit(changed)
            with self.assertRaises(ValueError):
                native.inventory(changed, "zstd_sys")

    def test_all_supplemental_upstream_tests_must_run(self):
        sample = "".join(f"test {name} ... ok\n" for name in zstd_tests.EXPECTED)
        sample += "test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.1s\n"
        self.assertEqual(zstd_tests.outcome(sample), zstd_tests.EXPECTED)
        for wrong in [sample.replace("dictionary", "checksum"), sample.replace("ok", "ignored", 1),
                      sample.replace("0 filtered", "1 filtered"), sample + sample]:
            with self.assertRaises(ValueError):
                zstd_tests.outcome(wrong)


if __name__ == "__main__":
    unittest.main()

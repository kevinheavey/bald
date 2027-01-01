"""Survey eligibility is stricter than finding an individual passed label."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import application as audit


class Survey(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.run = self.root / "run-checked"
        self.run.mkdir()
        workspace = patch("verified.WORKSPACE", self.root)
        workspace.start()
        self.addCleanup(workspace.stop)
        self.graph = {"reader": ["wire"], "wire": []}
        profile = dict(name="release")
        packages, expected, units, labels = {}, {}, [], {}
        for name, deps in (("bald", ["reader"]), *self.graph.items()):
            kind = ["bin"] if name == "bald" else ["lib"]
            src = self.root / name
            src.mkdir()
            path = src / ("main.rs" if name == "bald" else "lib.rs")
            path.write_text(f"// {name}")
            pkg = f"pkg:{name}"
            if name != "bald":
                label = f"//bald_translated/{audit.tree_hash(src)}/{name}"
                translated = self.root / label[2:]
                translated.mkdir(parents=True)
                (translated / path.name).write_bytes(path.read_bytes())
                labels[name] = label
            packages[name] = dict(cargo_profile=profile.copy(), features=[], eligible=name != "bald",
                                  external=name == "wire", blocked_by=[], blockers=[], dependencies=deps,
                                  package_id=pkg, label=labels.get(name))
            expected[name] = dict(kind=kind, profile=profile.copy(), features=[], package_id=pkg,
                                  source=str(path), original_sha256=audit.tree_hash(src))
            edges = [dict(index=len(units) + 1, extern_crate_name=d) for d in deps]
            units.append(dict(target=dict(name=name, kind=kind, src_path=str(path)), dependencies=edges,
                              mode="build", platform=audit.TARGET, pkg_id=pkg, profile=profile.copy(), features=[]))
        flags = ["--release", "--bin", "bald"]
        self.files = {
            "plan.json": dict(action="reach", roots=["bald"], target=audit.TARGET, cargo_flags=flags.copy(),
                              eligible_count=2, packages=packages,
                              scope=dict(application="bald", report="report.json", reusable_libraries=False)),
            "report.json": dict(application="bald", validated=True, target=audit.TARGET, flags=flags,
                                scope="selected application only", labels=labels, comparison=dict(units=3),
                                expected_units=expected, libraries={}),
            "cargo-units.json": dict(units=units, roots=[0], version=1),
            "summary.json": {key: {"passed MIR": 1} for key in ("workspace", "external")},
            "probes.json": {k: dict(stage="passed MIR") for k in self.graph},
        }

    def publish(self, files, status="failed", args=None):
        digests = {}
        for name, data in files.items():
            encoded = json.dumps(data).encode()
            (self.run / name).write_bytes(encoded)
            digests[name] = sha256(encoded).hexdigest()
        manifest = dict(id=self.run.name, status=status, args=args or ["reach", "bald", "--release"], sha256=digests)
        (self.run / "invocation.json").write_text(json.dumps(manifest))

    def test_focused_library_requires_a_successful_complete_closure(self):
        plan, capture = self.files["plan.json"], self.files["report.json"]
        args = ["reach", "small-app", "reader", "--release"]
        plan["roots"] = ["reader"]
        plan["packages"].pop("bald")
        plan["scope"]["application"] = capture["application"] = "small-app"
        plan["cargo_flags"][-1] = capture["flags"][-1] = "small-app"
        expected = capture["expected_units"]
        expected["small_app"] = expected.pop("bald")
        self.files["cargo-units.json"]["units"][0]["target"]["name"] = "small-app"
        self.publish(self.files, "succeeded", args)
        manifest, _, entries, selected = audit.focused(self.run, self.graph, "small-app", "reader")
        self.assertEqual(manifest["status"], "succeeded")
        self.assertEqual(entries.keys(), self.graph.keys())
        self.assertEqual(selected.keys(), self.graph.keys())
        with self.assertRaises(ValueError):
            audit.survey(self.run, self.graph)
        for graph in [{"reader": ["wire"]}, {**self.graph, "extra": []}, {"wire": []}]:
            with self.assertRaises(ValueError):
                audit.focused(self.run, graph, "small-app", "reader")
        self.publish(self.files, "failed", args)
        with self.assertRaises(ValueError):
            audit.focused(self.run, self.graph, "small-app", "reader")
        capture["comparison"]["units"] = 2
        self.publish(self.files, "succeeded", args)
        with self.assertRaises(ValueError):
            audit.focused(self.run, self.graph, "small-app", "reader")

    def binding_fixture(self, mutate=lambda _: None):
        files = deepcopy(self.files)
        plan, report = files["plan.json"], files["report.json"]
        provider = plan["packages"]["wire"]
        checked = report["expected_units"]
        checks = dict(original_sha256=checked["reader"]["original_sha256"], mir_sha256=["1" * 64, "2" * 64])
        data = dict(target=audit.TARGET, crate="wire", features=[], package_id=provider["package_id"],
                    original_sha256=checked["wire"]["original_sha256"], declarations={"call": {}},
                    consumers=dict(reader=dict(uses=["call"], checks=checks)))
        mutate(data)
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            folder = Path(tmp)
            (folder / "foreign-bindings.json").write_text(json.dumps(data))
            label = f"//bald_translated/{audit.tree_hash(folder)}/wire"
            staged = self.root / label[2:]
            staged.mkdir(parents=True, exist_ok=True)
            (staged / "foreign-bindings.json").write_bytes((folder / "foreign-bindings.json").read_bytes())
        report["labels"]["wire"] = label
        stage = "partial bindings"
        provider.update(label=label, classification=stage, transformations=[{"bindings": data}])
        plan["partial_bindings"] = 1
        files["probes.json"]["wire"] = dict(label=label, stage=stage, mir=True)
        files["summary.json"]["external"] = {stage: 1}
        return files

    def test_focused_binding_capture_requires_exact_successful_closure(self):
        files = self.binding_fixture()
        plan = files["plan.json"]
        plan["roots"] = ["reader"]
        plan["packages"].pop("bald")
        args = ["reach", "bald", "reader", "--release"]
        self.publish(files, "succeeded", args)
        manifest, _, entries, selected, abi = audit._bindings(self.run, self.graph, "wire", {"reader"}, "reader")
        self.assertEqual(manifest["status"], "succeeded")
        self.assertEqual(entries.keys(), self.graph.keys())
        self.assertEqual(selected.keys(), self.graph.keys())
        self.assertEqual(abi["crate"], "wire")
        with self.assertRaises(ValueError):
            audit.binding_survey(self.run, self.graph, "wire")
        for graph, root in [(self.graph, "wire"), ({**self.graph, "extra": []}, "reader")]:
            with self.assertRaises(ValueError):
                audit._bindings(self.run, graph, "wire", {"reader"}, root)
        for status, flags in [("failed", args), ("succeeded", ["reach", "bald", "wire", "--release"])]:
            self.publish(files, status, flags)
            with self.assertRaises(ValueError):
                audit._bindings(self.run, self.graph, "wire", {"reader"}, "reader")

    def test_checked_reexport_needs_both_captured_units(self):
        files = self.binding_fixture()
        entries = files["plan.json"]["packages"]
        provider, client = entries["wire"], entries["reader"]
        abi = provider["transformations"][0]["bindings"]
        checks = abi["consumers"]["reader"]["checks"]
        library, tests = (dict(mir_sha256=h, renumbered_allocations=0, resolved_uses_sha256="3" * 64)
                          for h in checks["mir_sha256"])
        item = dict(rule="application binding re-export", classification="foreign",
                    consumer="reader", consumer_label=client["label"], provider="wire",
                    provider_label=provider["label"], original_sha256=checks["original_sha256"],
                    library=library, test=tests)
        client["transformations"] = [item]
        self.assertEqual(audit.checked_reexport(entries, abi, "reader", "wire"), item)
        for wrong in [[], [item, item], [dict(item, provider_label=client["label"])],
                      [dict(item, library=tests)], [dict(item, test=library)], [dict(item, classification="identity")],
                      [dict(item, test=dict(tests, renumbered_allocations=-1))],
                      [dict(item, library=dict(library, resolved_uses_sha256=""))]]:
            client["transformations"] = wrong
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                audit.checked_reexport(entries, abi, "reader", "wire")

    def test_binding_survey_needs_every_selected_direct_consumer(self):
        def check(files):
            self.publish(files)
            return audit.binding_survey(self.run, self.graph, "wire")

        files = self.binding_fixture()
        _, entries, selected, data = check(files)
        self.assertEqual(entries.keys(), self.graph.keys())
        self.assertEqual(selected.keys(), self.graph.keys())
        self.assertEqual(data["consumers"]["reader"]["uses"], ["call"])
        with self.assertRaises(ValueError):
            audit.survey(self.run, self.graph)
        with self.assertRaises(ValueError):
            audit.binding_survey(self.run, {"wire": []}, "wire")
        for mutate in [
            lambda d: d.update(package_id="another"),
            lambda d: d.update(target="other"),
            lambda d: d["consumers"].clear(),
            lambda d: d["consumers"]["reader"].update(uses=["undeclared"]),
            lambda d: d["consumers"]["reader"].update(uses=["call", "call"]),
            lambda d: d["consumers"]["reader"]["checks"].update(original_sha256="0" * 64),
            lambda d: d["consumers"]["reader"]["checks"]["mir_sha256"].pop(),
        ]:
            with self.assertRaises(ValueError):
                check(self.binding_fixture(mutate))
        files["plan.json"]["packages"]["wire"]["transformations"][0]["bindings"]["features"] = ["changed"]
        with self.assertRaisesRegex(ValueError, "manifest"):
            check(files)

    def test_literal_outputs_are_bound_to_the_source_and_build_directory(self):
        source = self.root / "lib.rs"
        source.write_text('include!(concat!(env!("OUT_DIR"), "/table.rs"));\n')
        out = self.root / "out"
        out.mkdir()
        (out / "table.rs").write_bytes(b"fn table() {}")
        edit = dict(kind="include!", generated="table.rs", file="lib.rs", line=1,
                    sha256=sha256((out / "table.rs").read_bytes()).hexdigest(), checked=["library", "test"])
        unit = {"source": str(source)}

        def captured(*edits):
            return audit.generated_tree({"transformations": list(edits)}, unit)

        self.assertEqual(captured(edit), audit.tree_hash(out))
        (out / "extra.rs").write_bytes(b"")
        self.assertNotEqual(captured(edit), audit.tree_hash(out))
        with self.assertRaises(ValueError):
            captured(edit, edit)
        for key, value in [("file", "other.rs"), ("line", False), ("line", 2), ("checked", ["library"]),
                           ("sha256", "?"), ("generated", "../table.rs")]:
            with self.assertRaises(ValueError):
                captured(dict(edit, **{key: value}))
        source.write_text('include!(concat!(env!("OUT_DIR"), "/other.rs"));\n')
        with self.assertRaises(ValueError):
            captured(edit)

    def test_independent_cargo_output_is_checked_even_when_stdout_is_unchanged(self):
        from release_client import cargo_configuration
        root = self.root / audit.TARGET / "release"
        folder = root / "build/app/version"
        (folder / "run").mkdir(parents=True)
        (folder / "run/stdout").write_bytes(b"same")
        directory = folder / "out"
        directory.mkdir()
        output = directory / "names.rs"
        output.write_bytes(b"original")
        manifest = self.root / "Cargo.toml"
        manifest.write_text('[package]\nname = "app"\n')
        build = dict(build_script=dict(out_dir_sha256=audit.tree_hash(directory)))
        selected = {"app": dict(package_id="local", build_inputs=build)}
        script = dict(stdout_sha256=sha256(b"same").hexdigest(), package_id="local", target=True)
        reports = {"cargo-units.json": {"units": []}, "cargo-build.json": {"scripts": [script]}}
        lib = root / "deps/libapp.rlib"
        artifacts = {lib: dict(package_id="local", manifest_path=str(manifest), target=dict(name="app"))}

        def check():
            cargo_configuration(reports.__getitem__, selected, root, artifacts)

        check()
        output.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "different Cargo build outputs"):
            check()

    def test_build_script_configuration_rejects_extra_effects_and_unreviewed_host_inputs(self):
        files = self.binding_fixture()
        units = files["cargo-units.json"]["units"]
        library = units[2]
        target = dict(kind=["custom-build"], name="build-script-local", src_path="build.rs")
        edge = dict(extern_crate_name="build_script_local", index=3)
        library["dependencies"].append(edge)
        helper = dict(mode="build", platform=None, features=[], target=dict(name="helper", kind=["lib"]),
                      dependencies=[], pkg_id="registry+https://github.com/rust-lang/crates.io-index#helper@0.1.0")
        host = dict(pkg_id=library["pkg_id"], mode="build", platform=None, features=[], target=target,
                    dependencies=[dict(index=5, extern_crate_name="helper")])
        run = dict(host, mode="run-custom-build", platform=audit.TARGET, dependencies=[dict(edge, index=4)])
        units.extend([run, host, helper])
        files["plan.json"]["packages"]["wire"]["build_script"] = dict(cfgs=["linux"], env_keys=[])
        inputs = dict(cfgs=["linux"], out_dir_sha256=sha256(b"").hexdigest(), environment_sha256=sha256(b"{}").hexdigest())
        unit = files["report.json"]["expected_units"]["wire"]
        unit["build_inputs"] = dict(host_macros={}, build_script=inputs)
        script = dict(package_id=library["pkg_id"], target=True, cfgs=["linux"], env_keys=[], linked_libs=[],
                      linked_paths=[], link_directives=[], stdout_sha256="3" * 64)
        files["cargo-build.json"] = dict(scripts=[script])
        self.publish(files)
        audit.binding_survey(self.run, self.graph, "wire")
        for row, key, value in [
            (inputs, "cfgs", ["other"]), (inputs, "out_dir_sha256", "0" * 64),
            (helper, "dependencies", [edge]), (helper, "mode", "test"), (host["dependencies"][0], "index", -1),
            (host["dependencies"][0], "extern_crate_name", "changed"), (script, "target", False),
            (script, "cfgs", ["new"]), (script, "env_keys", ["OUT_DIR"]), (script, "linked_libs", ["c"]),
            (script, "link_directives", ["-lother"]), (script, "stdout_sha256", "bad"),
        ]:
            with self.subTest(key=key, value=value):
                previous = row[key]
                row[key] = value
                self.publish(files)
                with self.assertRaises(ValueError):
                    audit.binding_survey(self.run, self.graph, "wire")
                row[key] = previous

    def test_binding_replay_reaches_every_downstream_edge(self):
        files = self.binding_fixture()
        entries = files["plan.json"]["packages"]
        abi = entries["wire"]["transformations"][0]["bindings"]
        direct = abi["consumers"]["reader"]
        direct["provider_modules"] = dict(application="bald", library=[dict(name="os", module="")], test=[])
        graph = {"wire": [], "reader": ["wire"], "relay": ["reader"], "last-user": ["relay"], "other": []}
        selected = files["report.json"]["expected_units"]
        for n in ("relay", "last-user", "other"):
            entries[n] = dict(label=f"//{n}", transformations=[])
            selected[n.replace("-", "_")] = dict(original_sha256=sha256(n.encode()).hexdigest())
        for name in ("reader", "relay", "last-user"):
            source = selected[name.replace("-", "_")]["original_sha256"]
            a, b = direct["checks"]["mir_sha256"] if name == "reader" else ("6"*64, "7"*64)
            def record(h):
                return dict(mir_sha256=h, resolved_uses_sha256="3"*64, renumbered_allocations=0)
            entries[name]["transformations"] = [dict(
                rule="application binding re-export", classification="foreign", consumer=name,
                consumer_label=entries[name]["label"], provider="wire", provider_label=entries["wire"]["label"],
                original_sha256=source, library=record(a), test=record(b))]
        def paths():
            return audit._replays(graph, entries, selected, abi, "wire", {"reader"})
        self.assertEqual(paths(), ["last-user", "reader", "relay"])
        final = entries["last-user"]["transformations"]
        relay, = entries["relay"]["transformations"]
        proof = dict(uses=["call"], via=["reader"], original_sha256=relay["original_sha256"],
                     library=deepcopy(relay["library"]), test=deepcopy(relay["test"]))
        abi["forwarded_consumers"] = {"relay": proof}
        self.assertEqual(paths(), ["last-user", "reader", "relay"])
        for row, key, change in [
            (proof, "uses", ["extra"]), (proof, "uses", []), (proof, "uses", ["call", "call"]),
            (proof, "via", []), (proof, "via", ["other"]), (proof, "via", ["reader", "reader"]),
            (proof, "original_sha256", "3"*64), (proof["library"], "renumbered_allocations", False),
            (proof["library"], "mir_sha256", "2"*64), (proof["test"], "resolved_uses_sha256", "4"*64),
            (abi, "forwarded_consumers", {"reader": proof}), (abi, "forwarded_consumers", {"other": proof}),
            (entries["last-user"], "transformations", []),
            (entries["relay"], "transformations", []),
            (entries["other"], "transformations", final),
            (final[0], "consumer_label", "//shadow"),
            (final[0], "provider_label", "//shadow"),
            (final[0], "original_sha256", "4"*64),
            (final[0]["test"], "resolved_uses_sha256", "bad"),
            (final[0]["library"], "mir_sha256", "bad"),
            (final[0]["test"], "renumbered_allocations", True),
            (abi, "forwarded_consumers", {"relay": {"uses": ["extra"]}}),
            (direct["provider_modules"], "application", "elsewhere"),
        ]:
            with self.subTest(key=key):
                old, row[key] = row[key], change
                with self.assertRaises(ValueError):
                    paths()
                row[key] = old

    def test_checked_providers_are_never_whole_libraries(self):
        for stage, field in [("partial bindings", "partial_bindings"),
                             ("native declarations", "native_declarations")]:
            files = deepcopy(self.files)
            plan = files["plan.json"]
            plan[field] = 1
            entry = plan["packages"]["wire"]
            entry["classification"] = stage
            files["summary.json"]["external"] = {stage: 1}
            probe = dict(stage=stage, mir=True, label=entry["label"])
            files["probes.json"]["wire"] = probe
            self.publish(files)
            with self.assertRaisesRegex(ValueError, "missing checked application dependency wire"):
                audit.survey(self.run, self.graph)
            for row, key, value in [(plan, field, 0), (plan, field, True),
                                    (entry, "external", False), (entry, "classification", "library"),
                                    (probe, "mir", False), (probe, "label", "elsewhere"),
                                    (probe, "stage", "passed MIR")]:
                with self.subTest(stage=stage, key=key, value=value):
                    original = row[key]
                    row[key] = value
                    self.publish(files)
                    with self.assertRaisesRegex(ValueError, "count or origin|binding provider"):
                        audit.survey(self.run, self.graph)
                    row[key] = original

    def test_alias_requires_both_cargo_graphs_and_the_resolved_declaration(self):
        files = deepcopy(self.files)
        pkg = files["plan.json"]["packages"]["reader"]
        pkg["dependency_aliases"] = {"wire": "stream"}
        files["report.json"]["expected_units"]["reader"]["dependency_aliases"] = {"wire": "stream"}
        files["cargo-units.json"]["units"][1]["dependencies"][0]["extern_crate_name"] = "stream"
        record = dict(mir_sha256="1" * 64, namespaces_sha256="2" * 64, input_count=1)
        claim = dict(rule="dependency aliases", declarations=[dict(target="wire", alias="stream", reexport=True)],
                     checked=dict(library=record, test=record.copy()))
        pkg["transformations"] = [claim]
        self.publish(files)
        audit.survey(self.run, self.graph)
        for path, bad in [
            (["cargo-units.json", "units", 1, "dependencies", 0, "extern_crate_name"], "different"),
            (["report.json", "expected_units", "reader", "dependency_aliases"], {}),
            (["plan.json", "packages", "reader", "dependency_aliases"], {"wire": "other"}),
            (["plan.json", "packages", "reader", "transformations"], []),
            (["plan.json", "packages", "reader", "transformations", 0, "declarations", 0, "alias"], "different"),
            (["plan.json", "packages", "reader", "transformations", 0, "checked", "test", "input_count"], False),
            (["plan.json", "packages", "reader", "transformations", 0, "checked", "test", "mir_sha256"], "bad"),
        ]:
            altered = deepcopy(files)
            item = altered
            for field in path[:-1]:
                item = item[field]
            item[path[-1]] = bad
            self.publish(altered)
            with self.subTest(path=path), self.assertRaises(ValueError):
                audit.survey(self.run, self.graph)

    def test_closure_and_status(self):
        self.publish(self.files)
        result = audit.capture(self.run, self.graph)
        self.assertEqual(result["survey_status"], "failed")
        self.assertEqual(result["labels"].keys(), self.graph.keys())
        for graph in [{}, {"reader": []}, {"reader": ["wire"]}, {"wire": ["reader"]}]:
            with self.subTest(graph=graph), self.assertRaises(ValueError):
                audit.survey(self.run, graph)
        (self.run / "summary.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "changed summary"):
            audit.survey(self.run, self.graph)
        self.publish(self.files, status="succeeded")
        with self.assertRaisesRegex(ValueError, "inconsistent application"):
            audit.survey(self.run, self.graph)

    def test_build_script_edges_are_distinct_from_library_edges(self):
        units = self.files["cargo-units.json"]["units"]
        unit = units[2]
        target = dict(kind=["custom-build"], name="build-script-local", src_path="build.rs")
        edge = dict(extern_crate_name="build_script_local", index=3)
        unit["dependencies"].append(edge)
        host = dict(pkg_id=unit["pkg_id"], mode="build", platform=None, features=[], target=target, dependencies=[])
        run = dict(host, mode="run-custom-build", platform=audit.TARGET, dependencies=[dict(edge, index=4)])
        units.extend([run, host])
        self.files["plan.json"]["packages"]["wire"]["build_script"] = dict(cfgs=[], env_keys=[])
        self.publish(self.files)
        self.assertEqual(audit.survey(self.run, self.graph)[2].keys(), self.graph.keys())
        for index, changes in [
            (2, dict(dependencies=[])), (2, dict(dependencies=[edge, edge])),
            (2, dict(dependencies=[dict(edge, extern_crate_name="other")])),
            (3, dict(pkg_id="other")), (3, dict(features=["new"])),
            (3, dict(mode="build")), (3, dict(dependencies=[dict(edge, index=-1)])),
            (4, dict(pkg_id="other")), (4, dict(platform=audit.TARGET)),
            (4, dict(dependencies=[dict(edge, index=1)])),
        ]:
            files = deepcopy(self.files)
            files["cargo-units.json"]["units"][index].update(changes)
            self.publish(files)
            with self.subTest(index=index, changes=changes), self.assertRaises(ValueError):
                audit.survey(self.run, self.graph)

    def test_mismatched_capture(self):
        for path, value in [
            (["plan", "packages", "bald", "features"], ["extra"]),
            (["report", "expected_units", "reader", "profile", "name"], "debug"),
            (["report", "widths"], {"reader": {"validated": False}}),
            (["report", "libraries"], {"wire": {"layout": {}}}),
            (["report", "labels", "wire"], "other"),
            (["report", "validated"], False),
            (["summary", "external", "passed MIR"], 0),
            (["probes", "wire", "stage"], "interface"),
            (["cargo-units", "roots"], [1]),
            (["cargo-units", "units", 0, "dependencies"], []),
            (["cargo-units", "units", 1, "dependencies", 0, "index"], -1),
            (["cargo-units", "units", 1, "dependencies", 0, "extern_crate_name"], "renamed"),
            (["cargo-units", "units", 2, "features"], ["extra"]),
        ]:
            files = deepcopy(self.files)
            entry = files[path[0] + ".json"]
            for k in path[1:-1]:
                entry = entry[k]
            entry[path[-1]] = value
            self.publish(files)
            with self.subTest(path=path), self.assertRaises(ValueError):
                audit.survey(self.run, self.graph)

    def test_changed_source(self):
        self.publish(self.files)
        src = self.root / "wire/lib.rs"
        data = src.read_bytes()
        src.write_bytes(data + b"\n")
        with self.assertRaisesRegex(ValueError, "changed original source"):
            audit.survey(self.run, self.graph)
        src.write_bytes(data)
        staged = self.root / self.files["report.json"]["labels"]["wire"][2:]
        (staged / "lib.rs").write_bytes(data + b"\n")
        with self.assertRaisesRegex(RuntimeError, "generated package changed"):
            audit.survey(self.run, self.graph)


if __name__ == "__main__":
    unittest.main()

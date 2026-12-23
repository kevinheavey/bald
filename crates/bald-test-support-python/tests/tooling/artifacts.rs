use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::{evaluate_with, python_with};

fn artifacts(code: &str, data: Value) -> Value {
    evaluate_with(
        &mut python_with("zstandard==0.23.0"),
        &format!(
            r#"
from argparse import Namespace
from contextlib import redirect_stdout
from pathlib import Path
artifacts = load_script("artifacts.py")
with redirect_stdout(sys.stderr):
{code}
"#
        ),
        data,
    )
}

fn pack(root: &Path, method: &str, options: Value) -> PathBuf {
    let result = artifacts(
        r#"
    options = data["options"]
    for field in ("root", "capture", "directory"):
        if field in options:
            options[field] = Path(options[field])
    if "limit" in options:
        artifacts.PART_LIMIT = options.pop("limit")
    if "license" in options:
        options["license"] = list(map(Path, options["license"]))
    out = Path(data["out"])
    getattr(artifacts, data["method"])(Namespace(platform="test", out=out, **options))
    result = [str(path) for path in out.glob("*.json")]
"#,
        json!({"out": root.join("out"), "method": method, "options": options}),
    );
    let [manifest] = result.as_array().unwrap().as_slice() else { panic!("{result}") };
    PathBuf::from(manifest.as_str().unwrap())
}

fn fetch(manifest: &Path, root: &Path, name: &str, kind: &str, allow_host_differences: bool) -> Value {
    artifacts(
        r#"
    try:
        artifacts.fetch(Namespace(source=Path(data["source"]), root=Path(data["root"]), name=data["name"],
                                  kind=data["kind"], platform="test", allow_host_differences=data["allow"]))
        result = None
    except SystemExit as error:
        result = ["SystemExit", str(error)]
"#,
        json!({"source": manifest, "root": root, "name": name, "kind": kind, "allow": allow_host_differences}),
    )
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn write(root: &Path, name: &str, contents: &[u8]) {
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn tree(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fn visit(root: &Path, dir: &Path, files: &mut BTreeMap<PathBuf, Vec<u8>>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                visit(root, &path, files);
            } else if path.is_file() {
                files.insert(path.strip_prefix(root).unwrap().to_path_buf(), fs::read(&path).unwrap());
            }
        }
    }

    let mut files = BTreeMap::new();
    visit(root, root, &mut files);
    files
}

fn part_files(manifest: &Value) -> u64 {
    manifest["parts"].as_array().unwrap().iter().map(|part| part["files"].as_u64().unwrap()).sum()
}

fn pack_sample(root: &Path, limit: u64) -> PathBuf {
    let source = root.join("source");
    for (name, contents) in
        [("a.lib", vec![b'a'; 700]), ("nested/b.obj", vec![b'b'; 600]), ("nested/c.txt", vec![b'c'])]
    {
        write(&source, name, &contents);
    }
    pack(root, "pack_tree", json!({"directory": source, "name": "tool", "key": "k1", "kind": "tools", "limit": limit}))
}

#[test]
#[ignore = "requires managed Python and zstandard"]
fn groups_whole_files_into_parts_and_restores_exactly() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let manifest = pack_sample(root, 1000);
    let report = read_json(&manifest);
    assert_eq!(report["parts"].as_array().unwrap().len(), 2);
    assert_eq!(part_files(&report), 3);
    let restored = root.join("restored");
    assert_eq!(fetch(&manifest, &restored, "tool", "tools", false), Value::Null);
    assert_eq!(tree(&restored), tree(&root.join("source")));
}

#[cfg(unix)]
#[test]
#[ignore = "requires managed Python and zstandard"]
fn prefix_selection_packs_relative_and_absolute_symlinks_with_license() {
    use std::os::unix::fs::symlink;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let prefix = root.join("prefix");
    let multi = prefix.join("tool/bin/multi");
    write(&prefix, "tool/bin/multi", b"#!/bin/sh\n");
    symlink("multi", prefix.join("tool/bin/alias")).unwrap();
    fs::create_dir_all(prefix.join("tool-arm/bin")).unwrap();
    symlink(&multi, prefix.join("tool-arm/bin/ld")).unwrap();
    write(&prefix, "other/unrelated", b"not packed");
    let notice = root.join("COPYING");
    fs::write(&notice, b"license").unwrap();
    let manifest = pack(
        root,
        "pack_tree",
        json!({
            "directory": prefix, "name": "tool", "key": "k", "kind": "tools",
            "license": [notice], "only": ["tool", "tool-arm"], "license_prefix": "tool/licenses",
        }),
    );
    let restored = root.join("restored");
    assert_eq!(fetch(&manifest, &restored, "tool", "tools", false), Value::Null);
    assert_eq!(
        tree(&restored).into_keys().collect::<Vec<_>>(),
        ["tool/bin/alias", "tool/bin/multi", "tool/licenses/COPYING", "tool-arm/bin/ld"].map(PathBuf::from)
    );
    assert_eq!(fs::read_link(restored.join("tool/bin/alias")).unwrap(), Path::new("multi"));
    assert_eq!(fs::read_link(restored.join("tool-arm/bin/ld")).unwrap(), multi);
}

#[test]
#[ignore = "requires managed Python and zstandard"]
fn fetch_refuses_a_changed_part() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let manifest = pack_sample(root, 1 << 20);
    let report = read_json(&manifest);
    let part = root.join("out").join(report["parts"][0]["asset"].as_str().unwrap());
    fs::OpenOptions::new().append(true).open(part).unwrap().write_all(b"\0").unwrap();
    let result = fetch(&manifest, &root.join("restored"), "tool", "tools", false);
    assert_eq!(result[0], "SystemExit", "{result}");
}

#[cfg(unix)]
#[test]
#[ignore = "requires managed Python and zstandard"]
fn macho_capture_replays_at_fetch_root_and_checks_host_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let capture = root.join("caps/tool");
    write(&capture, "inputs/0-main.o", b"object");
    write(&capture, "1.macho-reuse", b"cache");
    write(&capture, "corpus.json", b"{}");
    let toolchain = root.join("toolchain.a");
    fs::write(&toolchain, b"host").unwrap();
    write(
        &capture,
        "links/exe.args",
        format!(
            "-arch\narm64\n{}/inputs/0-main.o\n{}\n-L{}/build/out\n-lSystem\n",
            capture.display(),
            toolchain.display(),
            root.display()
        )
        .as_bytes(),
    );
    let manifest = pack(
        &root,
        "pack_macho_capture",
        json!({"name": "tool", "capture": capture, "license": [], "cargo_lock": null}),
    );
    let report = read_json(&manifest);
    let paths: Vec<_> = report["host_required"].as_array().unwrap().iter().map(|entry| &entry["path"]).collect();
    assert_eq!(paths, [&json!(toolchain)]);
    let restored = root.join("restored");
    assert_eq!(fetch(&manifest, &restored, "tool", "captures", false), Value::Null);
    let tool = restored.join("tool");
    assert_eq!(
        tree(&tool).into_keys().collect::<Vec<_>>(),
        ["corpus.json", "inputs/0-main.o", "links/exe.args"].map(PathBuf::from)
    );
    let args = format!(
        "-arch\narm64\n{}/inputs/0-main.o\n{}\n-L{}/search/0\n-lSystem\n",
        tool.display(),
        toolchain.display(),
        tool.display()
    );
    assert_eq!(fs::read_to_string(tool.join("links/exe.args")).unwrap(), args);
    assert!(tool.join("search/0").is_dir());
    fs::write(&toolchain, b"other").unwrap();
    let result = fetch(&manifest, &restored, "tool", "captures", false);
    assert_eq!(result[0], "SystemExit", "{result}");
    assert_eq!(fetch(&manifest, &restored, "tool", "captures", true), Value::Null);
}

#[test]
#[ignore = "requires managed Python and zstandard"]
fn identical_capture_inputs_are_packed_once_and_restored_twice() {
    let temp = tempfile::tempdir().unwrap();
    let scratch = temp.path();
    let root = scratch.join("root");
    let files: [(&str, &[u8]); 4] = [
        ("build/Game.pdb", b"compiler pdb"),
        ("app-capture/inputs/d1/Game.pdb", b"compiler pdb"),
        ("app-capture/inputs/d1/game.lib", b"archive"),
        ("src/main.cpp", b"int main() {}"),
    ];
    for (name, contents) in files {
        write(&root, name, contents);
    }
    let manifest = artifacts(
        r#"
    from hashlib import sha256
    root = Path(data["root"])
    inputs = []
    for name in data["files"]:
        path = root / name
        contents = path.read_bytes()
        inputs.append({"path": str(path), "bytes": len(contents), "sha256": sha256(contents).hexdigest()})
    result = {"inputs": inputs, "cwd": str(root / "build"), "source": {"directory": str(root / "src")}}
"#,
        json!({"root": root, "files": files.map(|(name, _)| name)}),
    );
    write(&root, "app-capture/capture.json", manifest.to_string().as_bytes());
    let path =
        pack(scratch, "pack_windows_app", json!({"root": root, "name": "app", "license": [], "cargo_lock": null}));
    let mut manifest = read_json(&path);
    let copies = manifest["copies"].as_array().unwrap().len();
    assert_eq!(copies, 1);
    assert_eq!(part_files(&manifest) + copies as u64, 5);
    manifest["capture"] = Value::Null;
    fs::write(&path, manifest.to_string()).unwrap();
    let restored = scratch.join("restored");
    assert_eq!(fetch(&path, &restored, "app", "captures", false), Value::Null);
    for (name, contents) in files {
        assert_eq!(fs::read(restored.join(name)).unwrap(), contents);
    }
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires managed Python, zstandard, and glibc start files"]
fn linux_capture_leaves_distribution_files_to_the_host() {
    use std::os::unix::fs::symlink;

    let Some(host) = ["/usr/lib/x86_64-linux-gnu/crti.o", "/usr/lib/aarch64-linux-gnu/crti.o"]
        .into_iter()
        .map(Path::new)
        .find(|path| path.is_file())
    else {
        eprintln!("skipping: Linux capture: glibc start files unavailable");
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let capture = root.join("bench/app");
    let relative = host.strip_prefix("/").unwrap();
    let data = fs::read(host).unwrap();
    write(&capture, relative.to_str().unwrap(), &data);
    fs::write(capture.join(relative).with_file_name("libc.so"), "/* GNU ld script */\nGROUP ( libc.so.6 )\n").unwrap();
    symlink("usr/lib", capture.join("lib")).unwrap();
    write(&capture, "var/build/main.o", b"object");
    write(&capture, "var/build/00007-crti.o", &data);
    fs::create_dir(capture.join("var/build/raw-dylibs")).unwrap();
    write(&capture, "run-with", b"#!/bin/sh\n");
    let path = pack(
        &root,
        "pack_linux_capture",
        json!({
            "name": "app", "capture": capture, "license": [], "cargo_lock": [], "crates_from_objects": false,
        }),
    );
    let report = read_json(&path);
    let mut paths: Vec<_> =
        report["host_inputs"].as_array().unwrap().iter().map(|entry| entry["path"].as_str().unwrap()).collect();
    paths.sort();
    assert_eq!(paths, [format!("app/{}", relative.display()), "app/var/build/00007-crti.o".into()]);
    assert_eq!(part_files(&report), 3);
    let restored = root.join("restored");
    assert_eq!(fetch(&path, &restored, "app", "captures", false), Value::Null);
    let app = restored.join("app");
    assert_eq!(tree(&app), tree(&capture));
    assert_eq!(fs::read_link(app.join("lib")).unwrap(), Path::new("usr/lib"));
    assert!(app.join("var/build/raw-dylibs").is_dir());
}

#[test]
#[ignore = "requires managed Python and zstandard"]
fn only_paths_under_the_old_root_move() {
    let result = artifacts(
        "    result = artifacts.rewrite_root(*data)",
        json!([{"a": [r"D:\Work\x.obj", r"C:\tools\y.lib", r"-DCMAKE_LINKER=D:\work\bin\link.exe",
                      r"D:\work-other\z.obj", r"D:\work"], "n": 3}, r"D:\work", r"E:\new"]),
    );
    assert_eq!(
        result,
        json!({"a": [r"E:\new\x.obj", r"C:\tools\y.lib", r"-DCMAKE_LINKER=E:\new\bin\link.exe",
                                  r"D:\work-other\z.obj", r"E:\new"], "n": 3})
    );
}

#[test]
#[ignore = "requires managed Python and zstandard"]
fn recipes_under_different_roots_share_a_key() {
    let recipe = |root: &str| {
        json!({
            "configure": [format!(r"{root}\python\cmake.exe"), format!(r"-DCMAKE_LINKER={root}\bin\lld.exe")],
            "compiler": {"path": r"C:\tools\clang-cl.exe"},
        })
    };
    let one = recipe(r"D:\one");
    let two = recipe(r"E:\two");
    let result = artifacts(
        "    result = [artifacts.recipe_key(*pair) for pair in data]",
        json!([[one, r"D:\one"], [two, r"E:\two"], [one, r"D:\other"]]),
    );
    assert_eq!(result[0], result[1]);
    assert_ne!(result[0], result[2]);
}

#[test]
fn linux_run_with_leftover_capture_host_paths_point_into_the_capture() {
    let dir = tempfile::tempdir().unwrap();
    let capture = dir.path().join("rustc-driver");
    fs::create_dir_all(capture.join("root/build")).unwrap();
    fs::create_dir_all(capture.join("usr/lib")).unwrap();
    let script = "exec \"${L[@]}\" \\\n  '-L/root/build/raw-dylibs' \\\n  ''\"$D\"'/root/build/a.o' \\\n  '-L/usr/lib' \\\n  '/root/build/b.o'\n";
    fs::write(capture.join("run-with"), script).unwrap();
    let relocate = r#"
    artifacts.relocate_run_with(Path(data["capture"]))
    artifacts.relocate_run_with(Path(data["capture"]))
    result = Path(data["capture"], "run-with").read_text()
"#;
    let result = artifacts(relocate, json!({"capture": capture}));
    assert_eq!(
        result.as_str().unwrap(),
        "exec \"${L[@]}\" \\\n  '-L'\"$D\"'/root/build/raw-dylibs' \\\n  ''\"$D\"'/root/build/a.o' \\\n  '-L/usr/lib' \\\n  ''\"$D\"'/root/build/b.o'\n",
        "only arguments left absolute under the capture's own top-level directories move, once"
    );
}

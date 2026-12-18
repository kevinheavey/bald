"""Interrupt a trusted local incremental link changing exactly one archive."""
import json
import os
import signal
import subprocess

from script_support import sha256_file
from static_elf_verification import require


def interrupt(snapshot, driver, previous, previous_pin, dest, changed, *, cwd=None):
    # Reuse exactly the previous compiler invocation, changing one input.
    # link_snapshot intentionally strips crash hooks and rejects aborted
    # links. Import the interrupted image before the next process can repair it.
    manifest = previous / "manifest.json"
    require(sha256_file(manifest) == previous_pin, "changed predecessor")
    expected = json.loads(manifest.read_bytes())
    record = expected["record"]
    work = cwd or changed.parent
    require(record["cwd"] == str(work) and changed.is_relative_to(work), "wrong replay directory")
    digest = sha256_file(changed)
    entry, = [row for row in expected["files"] if row["path"] == str(changed)]
    require(entry["sha256"] != digest, "missing edit before interruption")
    entry["sha256"] = digest
    # As link_snapshot run-edits does, place the relink cache from this
    # process's environment: it is not part of the record.
    location = {key: os.environ[key] for key in ("BALD_CACHE", "HOME", "XDG_CACHE_HOME") if key in os.environ}
    env = dict(record["environment"], **location, BALD_INTERNAL_TEST_COMMIT_CRASH="1")
    run = subprocess.run([driver, *record["argv"]], cwd=work, env=env, capture_output=True, timeout=60)
    require(run.returncode == -signal.SIGABRT, f"expected interrupted commit: {run}")
    require(sha256_file(changed) == digest, "input changed during interrupted link")
    path = work / "record.json"
    path.write_text(json.dumps(record))
    pin = subprocess.check_output([snapshot, "import", dest, driver, path], cwd=work, timeout=60)
    actual = json.loads((dest / "manifest.json").read_bytes())
    require(expected["output_sha256"] != actual["output_sha256"], "interruption left stale image")
    expected["output_sha256"] = actual["output_sha256"]
    require(actual == expected, f"interruption changed more than {changed} and its linked image")
    return pin.decode().strip()

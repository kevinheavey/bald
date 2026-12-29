"""Run inside the disposable Gentoo image before any build."""
import json
from pathlib import Path


def verify(root, rows):
    installed = {str(p.relative_to(root)) for p in root.glob("*/*") if p.is_dir()}
    expected = {cpv for cpv, _ in rows}
    if installed != expected:
        raise ValueError(f"VDB differences: {sorted(installed ^ expected)}")
    for cpv, fields in rows:
        for name, value in fields.items():
            path = root / cpv / name
            actual = path.read_text().strip() if path.exists() else None
            if actual != value:
                raise ValueError(f"{path}: expected {value!r}, found {actual!r}")


if __name__ == "__main__":
    verify(Path("/var/db/pkg"), json.loads(Path("/seed/dependencies.json").read_text()))

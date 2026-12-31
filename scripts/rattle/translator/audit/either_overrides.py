"""Exercise the ordinary translator and its concrete dispatch checks."""
import subprocess

from verified import ROOT


if __name__ == "__main__":
    for client in ["overrides", "dispatch"]:
        subprocess.run([ROOT / "run", "compare", "either",
                        f"audit/either/{client}.rs", "--release"], cwd=ROOT, check=True)

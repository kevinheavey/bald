"""Exercise the complete library with an unmodified mutable-text client."""
import subprocess

from verified import ROOT


if __name__ == "__main__":
    subprocess.run([ROOT / "run", "compare", "either", "audit/either/client.rs",
                    "--release"], cwd=ROOT, check=True)

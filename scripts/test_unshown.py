#!/usr/bin/env python3
"""Check which theorems unshown.py finds without an example, and what Lean says about their proofs."""

import importlib.util
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
PROOFS = """
structure Tiny (x : Nat) : Prop where
  low : x < 9
structure Claims (f : Nat → Nat) : Prop where
  small : ∀ x, Tiny x → Tiny (f x)
-- Importing the batch checker must leave our Known unambiguous.
namespace Input
structure Known where
  n : Nat
  small : n < 3
end Input
open Input
theorem tiny : Tiny 3 := ⟨by decide⟩
theorem some_tiny : ∃ x, Tiny x := ⟨_,tiny⟩
theorem small (x : Nat) (h : Tiny x) : x < 10 := by have := h.low; omega
theorem uses (x : Nat) (h : Tiny x) : x < 11 := by have := small x h; omega
theorem packed (_ : Known) : 1 = 1 := rfl
theorem many (x : List Nat) (_ : ∀ n ∈ x, n < 4) (_ : x.length = 3) : 1 = 1 := rfl
theorem wide (_ : System.Platform.numBits = 64) : 1 = 1 := rfl
theorem direct : 3 < 10 := small _ tiny
theorem assumed : Claims id := ⟨fun x h => by have := small x h; exact h⟩
theorem handed : Claims id := ⟨fun _ h => by have := small 3 tiny; exact h⟩
theorem taken : ∃ n, n < 10 := by obtain ⟨x,h⟩ := some_tiny; exact ⟨_,small x h⟩
theorem shown : 3 < 10 ∧ True := by have h : Tiny 3 := tiny; exact ⟨small _ h,trivial⟩
theorem bare : ∃ f : Nat → Nat, ∀ x, Tiny x → f x < 10 := ⟨id,small⟩
theorem through : 3 < 11 := uses _ tiny
inductive Aeneas.Std.Result (α : Type) where
  | ok (v : α) | fail
inductive bald_par.Par where
  | alone
open Aeneas.Std.Result
def half (_ : bald_par.Par) (n : Nat) : Aeneas.Std.Result Nat := if n % 2 = 0 then ok (n / 2) else fail
theorem fixed (par : bald_par.Par) (m : Nat) (_ : half par 4 = ok m) : 1 = 1 := rfl
theorem general (par : bald_par.Par) (n m : Nat) (_ : half par n = ok m) : 1 = 1 := rfl
"""


def load():
    spec = importlib.util.spec_from_file_location("unshown", SCRIPTS / "unshown.py")
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


class Unshown(unittest.TestCase):
    def graph(self, rows):
        script = load()
        with tempfile.TemporaryDirectory() as temp:
            (Path(temp) / "entry.tsv").write_text("".join("\t".join(row) + "\n" for row in rows))
            return script, script.Graph([Path(temp)])

    def test_rows(self):
        """An application counts only if the proof hands over the hypotheses, and an end covers what it uses."""
        script, graph = self.graph([
            ("a", "M", "open", "", "own:P", "Eq", ""), ("example", "M", "closed", "M:a M:b", "", "Eq", "M:a"),
            ("b", "M", "open", "", "own:P shared", "Eq", ""), ("c", "M", "open", "M:d M:e", "quantifier", "Eq", "M:d M:e"),
            ("d", "M", "open", "", "own:Q", "Eq", ""), ("e", "M", "open", "", "own:Q", "Eq", ""), ("plain", "M", "open", "", "", "Eq", ""),
            ("p", "M", "closed", "", "", "P", "")])
        text = "".join(f"#print axioms {name}\n" for name in ("a", "b", "c", "d", "e", "plain"))
        self.assertEqual(sorted(script.unshown(graph, {"M": text}, "")), [(3, "M:b", "own:P shared", "apply"), (3, "M:c", "quantifier", "none")])
        # The documents name `M` and `e`.
        self.assertEqual(sorted(script.unshown(graph, {"M": text}, "see `e` in [M](M.lean)")), [
            (1, "M:e", "own:Q", "missing: Q"), (2, "M:b", "own:P shared", "apply"), (2, "M:c", "quantifier", "none")])

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            shutil.copy(SCRIPTS / "aeneas-chain.lean", folder / "AeneasChain.lean")
            (folder / "Small.lean").write_text(PROOFS)
            (folder / "Graph.lean").write_text('import AeneasChain\n#check_files "Small" #unused #graph "small.tsv"\n')
            shutil.copy(SCRIPTS.parent / "lean-toolchain", folder)
            for command in (["-o", "AeneasChain.olean", "-i", "AeneasChain.ilean", "AeneasChain.lean"], ["Graph.lean"]):
                done = subprocess.run(["env", f"LEAN_PATH={folder}", "lean", *command], cwd=folder, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual((done.returncode, done.stdout), (0, ""))
            rows = {row[0]: row for row in (line.split("\t") for line in (folder / "small.tsv").read_text().splitlines())}
        self.assertEqual({name: (rows[name][2], rows[name][4]) for name in ("small", "packed", "many", "wide", "direct", "assumed", "taken",
                                                                             "fixed", "general")}, {
            "small": ("open", "own:Tiny"), "packed": ("open", "data:Input.Known"), "many": ("open", "quantifier shared"), "wide": ("closed", ""),
            "direct": ("closed", ""), "assumed": ("inner", ""), "taken": ("closed", ""),
            "fixed": ("open", "run"), "general": ("open", "")})
        self.assertEqual({name for name, row in rows.items() if "Small:small" in row[6].split()}, {"uses", "direct", "handed", "taken", "shown"})
        self.assertIn("Small:uses", rows["through"][6].split())


if __name__ == "__main__":
    unittest.main()

import BindOrphans

namespace BindOrphans.Controls

-- Files have different first_global offsets. File 4 has a weak symbol,
-- file 5 an unrelated one. Global 7 can have a surviving definition.
private def a : Site := ⟨1, 3⟩
private def b : Site := ⟨2, 4⟩
private def c : Site := ⟨3, 5⟩
private def weak : Site := ⟨4, 6⟩
private def different : Site := ⟨5, 8⟩
private def live : Site := ⟨0, 2⟩

private def tables (sectionDef : Option Site) (rank : Nat) : Tables where
  firstGlobal f := f
  fileGlobals _ offset := offset + 5
  binding p := if p = weak then 2 else 1
  sectionDef id := if id = 7 then sectionDef else none
  rank _ := rank

private def run (t : Tables) (xs : List Site) (allow := false) :=
  (check t allow [.other] xs).errors

example : run (tables (some live) 3) [a, b] =
    [.other, .duplicate 7 live a, .duplicate 7 live b] := by decide
example : run (tables none 0) [a, different, weak, b, c] =
    [.other, .duplicate 7 a b, .duplicate 7 b c] := by decide
example : run (tables (some live) 1) [a, b] = [.other, .duplicate 7 a b] := by decide
example : run (tables none 3) [weak, a, different] = [.other] := by decide
example : run (tables (some live) 3) [weak] = [.other] := by decide
example : run (tables (some live) 3) [a, b] true = [.other] := by decide
example : run (tables none 0) [a, b] true = [.other] := by decide

-- Exercise the theorem hypotheses on those tables as well as reducing
-- the loop. The gap includes both a different ID and a weak use of ID 7.
example : ∃ rest, (run (tables (some live) 3) [a, b]) =
    [.other] ++ .duplicate 7 live a :: rest :=
  kept (tables (some live) 3) [.other] [] [b] a live (by decide) rfl rfl

example : ∃ rest, (run (tables none 0) [a, different, weak, b, c]) =
    (run (tables none 0) [a, different, weak]) ++ .duplicate 7 a b :: rest := by
  apply dropped (tables none 0) [.other] [] [different, weak] [c] b a
    (by decide) (by decide) rfl (by decide)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

#print axioms BindOrphans.competing
#print axioms BindOrphans.diagnostic
#print axioms BindOrphans.allowed
#print axioms BindOrphans.kept
#print axioms BindOrphans.dropped

end BindOrphans.Controls

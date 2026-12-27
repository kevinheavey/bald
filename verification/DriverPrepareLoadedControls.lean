import DriverPrepareLoaded

namespace DriverPrepareLoaded

private def frame : Frame Nat := ⟨1, 2, 4, 6, 8, 296, 297, 627, false, .Executable⟩

private def observe (f : Frame Nat) : Option (Bool × Bool × List (RawInput Nat)) :=
  match prepare_link_expanded (B := Nat) (P := Nat) f [.Object 7, .Object 1, .Object 7] with
  | some (.materialize_partial _ _ xs lld reloc _) => some (lld, reloc, xs)
  | _ => none

theorem flags :
    let xs := [RawInput.Object 7, .Object 1, .Object 7]
    observe frame = some (false, false, xs) ∧
    observe { frame with output_kind := .Relocatable } = some (false, true, xs) ∧
    observe { frame with ld_lld := true, output_kind := .Pie } = some (true, false, xs) ∧
    observe { frame with output_kind := .Shared } = some (false, false, xs) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem boundary :
    scan [.Member 1, .Lto 2, .Object 3, .Dso 4, .Member 5] = some (2, true) ∧
    direct_raw_members 8191 false = false ∧
    direct_raw_members 8192 false = true ∧ direct_raw_members 8192 true = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem overwrite :
    let calls : Option (Dispatch Nat Nat Nat Nat) :=
      prepare_link_expanded frame [.Object 7, .Object 1, .Object 7]
    let old : PreparedLink Nat := ⟨77, some [99]⟩
    atJoin calls (some ([4, 5], some [0, 2])) (some old) = some ⟨77, some [0, 2]⟩ ∧
    atJoin calls (some ([4, 5], none)) (some old) = some ⟨77, none⟩ ∧
    atJoin calls none (some old) = none ∧
    atJoin calls (some ([4, 5], none)) none = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms flags
#print axioms boundary
#print axioms overwrite

end DriverPrepareLoaded

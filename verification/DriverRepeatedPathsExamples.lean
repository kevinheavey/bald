import DriverRepeatedPaths

/-! Controls for the selection predicate. The report may list files out
of order. Exchanging their symbol homes or retained sections matters. -/

namespace DriverRepeatedPaths.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def file (path : String) : ObjectFile :=
  { (default : ObjectFile) with path, machine := .x86 }

private def text : Contribution :=
  ⟨1, ".text", 1, 6, 1, 1, 0, 0, ⟨#[0xc3]⟩, #[]⟩

private def obj (name : String) : ObjectFile :=
  { file "same.o" with
    sections := #[default, text],
    symbols := #[default, ⟨name, 1, 2, 0, .inside 1, 0, 1, 0⟩] }

private def program : Selection :=
  { options := {fixed := true, undefined := ["other"]}, atoms := #[⟨0, text⟩, ⟨4, text⟩],
    link := {bases := #[2, 4, 4, 4, 4], source := {
      files := #[obj "_start", file "<common>", file "b.o", file "--defsym", obj "other"],
      names := #[#[none, some 0], #[], #[], #[], #[none, some 1]],
      globals := #[{name := "_start", owner := .regular 0 1, regular := true, strong := true},
        {name := "other", owner := .regular 4 1, regular := true, strong := true}],
      index := {("_start", 0), ("other", 1)}}}}

private def report : Chosen :=
  { files := [("same.o", 1), ("b.o", 0), ("same.o", 0)],
    homes := {("_start", .inside ("same.o", 0) 1 0), ("other", .inside ("same.o", 1) 1 0)},
    visibility := {("_start", 0), ("other", 0)},
    kept := {(("same.o", 0), 1), (("same.o", 1), 1)} }

example : Chosen.called program 4 = ("same.o", 1) := by cbv
example : report.sameFiles program = true := by cbv
theorem positive : report.Fits program := by
  apply List.all_eq_true.mp
  have noExports : report.misexported program = [] := by
    have empty : exported program.options program.link = [] := by cbv
    have none_ : exportable program.options program.link = [] := by cbv
    simp only [Chosen.misexported, empty, none_, List.map_nil, Std.HashSet.ofList_nil,
      Std.HashSet.toList_empty, show report.exports = ∅ from rfl, List.filter_nil, List.append_nil]
  unfold Chosen.conditions
  rw [noExports]
  cbv

private def swapped : Chosen :=
  { report with homes := {("_start", .inside ("same.o", 1) 1 0),
    ("other", .inside ("same.o", 0) 1 0)} }

example : swapped.sameFiles program = true := by cbv
theorem wrongHomes : ¬ swapped.Fits program := by
  intro h
  have used : 0 ∈ swapped.used program := by
    have e : swapped.used program = [0, 1] := by cbv
    simp [e]
  have bad := (h.home_index (i := 0) (j := 4) (n := 1) (off := 0) used
    (by cbv) (by cbv) (by cbv) (by cbv)).mp (by cbv)
  contradiction

example : ({ report with files := [("same.o", 0), ("b.o", 0), ("same.o", 0)] } :
    Chosen).sameFiles program = false := by cbv

private def one (n : Nat) : Chosen :=
  { report with kept := {(("same.o", n), 1)} }

example : (one 0).keeps program (0, 1) = true ∧ (one 0).keeps program (4, 1) = false ∧
    (one 1).keeps program (0, 1) = false ∧ (one 1).keeps program (4, 1) = true := by
  cbv

#print axioms positive
#print axioms wrongHomes

end DriverRepeatedPaths.Examples

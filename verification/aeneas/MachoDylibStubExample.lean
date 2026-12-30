import MachoDylibStub
import MachoDylibReadCases
import Evaluate

/-! What `record_ok` says about the stub of `MachoDylibReadCases`. -/
open Aeneas Aeneas.Std Result bald_macho_dylib MachoDylibStub MachoDylibReadCases
open MachoLink (Library LibraryExport)
open MachoLink.Bald
namespace MachoDylibStubExample
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
run_def found : yaml.record stub

/-- The library `title`, which exports one name and passes on the libraries `out`. -/
def made (title : String) (own : String) (out : List String) : Library :=
  { path := "", installName := title, current := 65536, compatibility := 65536, platforms := [], exports := #[⟨own,false,false⟩], reexports := out, runpaths := [], clients := [], umbrella := none, deadStrippable := false }
def a := made "a" "a" ["b"]
def others := [made "b" "b" ["c"],made "d" "d" ["e"]]

theorem names_ {own title : String} {out e w t} (h : e = [own] ∧ w = [] ∧ t = []) : Stub.Names (fun _ => true) e w t (made title own out) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨fun x => by simp [made,eq_comm],fun x => by simp [made],fun x => by simp [made]⟩

theorem same : Stub.SameFile (fun _ => true) (file stub) (a::others) := by
  have libs : (file stub).libraries = [⟨"a",65536,65536,0,0,0,0,false⟩,⟨"b",65536,65536,1,0,0,1,false⟩,⟨"d",65536,65536,2,0,0,2,false⟩] := by decide +kernel
  refine ⟨by rw [libs]; rfl,fun i p l h1 h2 => ?_,fun l h x => ?_,fun l h => ?_,?_,?_,?_⟩
  · rw [libs] at h1
    match i with
    | 0 =>
      cases h1; cases h2
      exact ⟨rfl,rfl,rfl,names_ (by decide +kernel),fun x => by rw [show (file stub).owned _ _ 0 _ = ["b"] by decide +kernel]; rfl,fun h => absurd rfl h⟩
    | 1 =>
      cases h1; cases h2
      exact ⟨rfl,rfl,rfl,names_ (by decide +kernel),fun x => by rw [show (file stub).owned _ _ 1 _ = ["c"] by decide +kernel]; rfl,fun h => absurd rfl h⟩
    | 2 =>
      cases h1; cases h2
      exact ⟨rfl,rfl,rfl,names_ (by decide +kernel),fun x => by rw [show (file stub).owned _ _ 2 _ = ["e"] by decide +kernel]; rfl,fun h => absurd rfl h⟩
    | i+3 => simp at h1
  · cases h; rw [show (file stub).clients = [] by decide +kernel]; rfl
  · cases h; rfl
  · rw [libs]; intro p h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [libs]
    intro i j p q le h1 h2
    match i, j with
    | 0, 0 => cases h1; cases h2; decide
    | 0, 1 => cases h1; cases h2; decide
    | 0, 2 => cases h1; cases h2; decide
    | 1, 1 => cases h1; cases h2; decide
    | 1, 2 => cases h1; cases h2; decide
    | 2, 2 => cases h1; cases h2; decide
    | i+3, _ => simp at h1
    | _, j+3 => simp at h2
    | 1, 0 => omega
    | 2, 0 => omega
    | 2, 1 => omega
  · rw [libs,show (file stub).reexports.length = 3 by decide +kernel]; decide

/-- **`a` passes on `b` of the file and `c` outside of it.** -/
theorem recorded : (taken found).Means (fun _ => true) a others ∧ found.inlined.val.map (·.reexported) = [true,false] ∧ found.reexported.val = ["c"] :=
  ⟨record_ok found_run same,by decide +kernel,by decide +kernel⟩
#print axioms recorded
end MachoDylibStubExample

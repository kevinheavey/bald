import TbdRead
import Evaluate

/-! A text stub of a library with one function, as Bald and the Lean linker read it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_tbd_lines RustText
namespace TbdExample
set_option maxRecDepth 100000

/-- It has no versions, so nothing here reads one. -/
instance : Foreign Unit where
  function0 s := ok (match MachoLink.Read.readVersion (S s) with
    | .ok n => if h : n < 2^32 then .Ok ⟨BitVec.ofNatLT n h⟩ else .Err ()
    | .error _ => .Err ())

def keeper : Keep Unit := { keep := fun _ _ => ok true, runtime := fun _ => ok true }

abbrev text := "--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: /a\nexports:\n - symbols: [_a]\n..."
def stub_ : Str := (Evaluate.text text).deref
def want : targets.Want := { cpu := (Evaluate.text "arm64").deref, platform := (Evaluate.text "macos").deref, implicit := false }

set_option maxHeartbeats 0 in
run_def found : bald_macho_tbd_lines.read keeper stub_ want ()
theorem versions : Versions Unit := by
  intro s r h n e
  have h : ok (match MachoLink.Read.readVersion (S s) with
    | .ok n => if h : n < 2^32 then .Ok ⟨BitVec.ofNatLT n h⟩ else .Err ()
    | .error _ => .Err ()) = ok r := h
  rw [e] at h
  have small : n < 2^32 := by
    unfold MachoLink.Read.readVersion at e
    split at e
    · obtain ⟨_,x,e⟩ := MachoLink.Bald.Stub.ok_split e
      have x := MachoLink.Bald.Stub.ok_require x
      cases e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at x
      dsimp only
      omega
    · cases e
  simp only [small] at h
  exact ⟨_,(ParseRun.same h).symm,rfl⟩

def file : ByteArray := ⟨(raw stub_.val).toArray⟩

/-- **Both find one library in this stub, and say the same about it.** -/
theorem found_same : ∃ libs, MachoLink.Library.readStub "a" ⟨.arm64,1⟩ file false = .ok libs ∧ libs.size = 1 ∧ MachoLink.Bald.Stub.SameFile (fun _ => true) (bald_macho_tbd_lines.file found) libs.toList := by
  have some_ : (match MachoLink.Library.readStub "a" ⟨.arm64,1⟩ file false with | .ok _ => true | .error _ => false) = true := by decide +kernel
  cases e : MachoLink.Library.readStub "a" ⟨.arm64,1⟩ file false with
  | error => rw [e] at some_; cases some_
  | ok libs =>
    have same := stub_ok (keeper := keeper) (keep := ()) (asked := fun _ => true) (rt := true) ⟨fun _ => rfl,rfl⟩ (fun x => by cases x) versions (want := want) (link := ⟨.arm64,1⟩) ⟨by decide +kernel,by decide +kernel⟩ (stub := found)
      found_run (b := file) (by simp [file]) "a" e
    exact ⟨libs,rfl,same.count.symm.trans (by decide +kernel),same⟩
#print axioms found_same
end TbdExample

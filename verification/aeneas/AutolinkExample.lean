import AutolinkRequests
import RunForward

/-! `-lz -framework C` asks for a library and a framework. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_autolink RunForward
namespace AutolinkExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def words : Slice String := slice ["-lz","-framework","C"]
def asked : alloc.vec.Vec Asked := ⟨slice [.Library (slice [122#u8]),.Framework (slice [67#u8])]⟩

-- The bytes of the words and of the options that they are compared with.
theorem lz : alloc.string.String.bytes "-lz" = [45#u8,108#u8,122#u8] := by decide +kernel
theorem fw : alloc.string.String.bytes "-framework" = [45#u8,102#u8,114#u8,97#u8,109#u8,101#u8,119#u8,111#u8,114#u8,107#u8] := by decide +kernel
theorem c : alloc.string.String.bytes "C" = [67#u8] := by decide +kernel
theorem framework (h) : toStr "-framework" h = slice [45#u8,102#u8,114#u8,97#u8,109#u8,101#u8,119#u8,111#u8,114#u8,107#u8] :=
  Slice.ext _ _ ((RustText.toStr_bytes _ _).trans (fw.trans (Slice.from_val _ _).symm))
theorem library (h) : toStr "-l" h = slice [45#u8,108#u8] :=
  Slice.ext _ _ ((RustText.toStr_bytes _ _).trans ((by decide +kernel : RustText.bytes "-l" = [45#u8,108#u8]).trans (Slice.from_val _ _).symm))
theorem text {w : String} {l : List Std.U8} (h : alloc.string.String.bytes w = l) (n : l.length ≤ Std.Usize.max) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref w = ok (.from l n) := by
  subst h
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  exact dite_eq_left n

theorem cut : core.str.pattern.width [[45#u8,108#u8]] [45#u8,108#u8,122#u8] = some 2 := by decide +kernel
theorem dropped (h) : Str.dropBytes (.from [45#u8,108#u8,122#u8] h) 2 = slice [122#u8] := by
  apply Slice.ext; simp only [Str.dropBytes,slice,Slice.from_val]; rfl

theorem run : requests words = ok (asked,false) := by
  set_option maxRecDepth 100000 in
  forward [words,slice,asked,lz,fw,c,framework,library,text lz (by small),text c (by small),cut,dropped]

theorem found : List.Forall₂ Means asked.val [.named "z" false .regular,.framework "C" .regular] :=
  (requests_ok run (by rw [show words.val = ["-lz","-framework","C"] from Slice.from_val _ _]; rfl)).2
#print axioms found
end AutolinkExample

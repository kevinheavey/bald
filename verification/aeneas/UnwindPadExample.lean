import UnwindPad
import UnwindFrames

/-! Two objects' parts of `__eh_frame` with room between them, for which the assumptions about padding hold. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Record Frame walk)
namespace UnwindPadExample

def cie : List Std.U8 := [16#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8, 1#u8,122#u8,82#u8,0#u8, 1#u8,120#u8,30#u8,1#u8, 16#u8,12#u8,31#u8,0#u8]
/-- The record of a function of 8 bytes, whose start is `at_` bytes behind the field that says so. -/
def fde (at_ : Std.U8) : List Std.U8 :=
  [28#u8,0#u8,0#u8,0#u8, 24#u8,0#u8,0#u8,0#u8, at_,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 0#u8,68#u8,14#u8,16#u8,0#u8,0#u8,0#u8,0#u8]
def zeros : List Std.U8 := [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]

/-- The first object's part has 60 bytes, of which the last 8 are free. The second starts at 60. -/
def s : Slice Std.U8 := .from (cie ++ fde 200#u8 ++ zeros ++ (cie ++ fde 180#u8)) (by simp [cie,fde,zeros]; scalar_tac)
def b : ByteArray := LinkBytes.bytes s.val
def t : Table := ⟨0,4096,112⟩
def starts : Slice Std.Usize := .from [0#usize,60#usize] (by simp; scalar_tac)

def taken (stop p : Nat) : List Record := match walk b t stop p [] #[] with | .ok rs => rs.toList | .error _ => []
/-- Where the functions start and end. -/
def codes (rs : List Record) : List (Option (Nat × Nat)) := rs.map fun r => r.frame.map fun f => (f.start,f.stop)
theorem one : codes (taken 60 0) = [none,some (4324,4332)] := by decide +kernel
theorem two : codes (taken 112 60) = [none,some (4364,4372)] := by decide +kernel

theorem ran {stop p : Nat} (h : taken stop p ≠ []) : walk b t stop p [] #[] = .ok (taken stop p).toArray := by
  unfold taken at h ⊢
  split at h
  · next rs e => rw [e]
  · exact absurd rfl h

/-- **After the padding, a reader finds both functions**, though 8 zeros stood between the parts. -/
theorem padded_ : ∃ r, pad_contribution_gaps s starts = ok r ∧ ∃ all, MachoLink.Runtime.Frames.read (LinkBytes.bytes r.val) t = .ok all ∧
    (∃ f, MachoLink.Runtime.Frames.scan all 4326 = some f ∧ f.start = 4324) ∧ ∃ f, MachoLink.Runtime.Frames.scan all 4366 = some f ∧ f.start = 4364 := by
  have some1 : taken 60 0 ≠ [] := fun h => by have := one; rw [h] at this; cases this
  have some2 : taken 112 60 ≠ [] := fun h => by have := two; rw [h] at this; cases this
  have own := UnwindFrames.Holds.own s.val
  obtain ⟨r,run,len,reads⟩ := UnwindPad.padded (b := b) (t := t) (s := s) (starts := starts) (parts := [taken 60 0,taken 112 60]) rfl (by decide) ⟨own.room,fun k _ _ h => own.same k h⟩ rfl
    ⟨by decide,by decide,ran some1,by decide,ran some2⟩ (.inl some1)
  refine ⟨r,run,?_⟩
  have mine := UnwindFrames.Holds.own r.val
  have size : r.val.length = 112 := len
  obtain ⟨all,read,-,scans⟩ := reads (LinkBytes.bytes r.val) ⟨mine.room.trans' (by rw [size]; exact Nat.le_refl _),fun k _ _ h => mine.same k h⟩
  have first : ((MachoLink.Runtime.Frames.scan [taken 60 0,taken 112 60].flatten 4326).map (·.start)) = some 4324 := by decide +kernel
  have second : ((MachoLink.Runtime.Frames.scan [taken 60 0,taken 112 60].flatten 4366).map (·.start)) = some 4364 := by decide +kernel
  have there : ∀ {pc n}, ((MachoLink.Runtime.Frames.scan [taken 60 0,taken 112 60].flatten pc).map (·.start)) = some n → ∃ f, MachoLink.Runtime.Frames.scan all pc = some f ∧ f.start = n := by
    intro pc n h
    obtain ⟨f,is,start⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k,same⟩ := scans pc
    rw [is] at same
    exact ⟨_,same,start⟩
  exact ⟨all,read,there first,there second⟩

#print axioms padded_
end UnwindPadExample

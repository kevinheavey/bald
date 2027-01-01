import SweptFiles
import RunForward

/-! Two files. In the first, section 1 is marked, section 2 is not, and section 3 describes section 2 (SHF_LINK_ORDER). The second has a mask that drops
section 0, and an unmarked section 1. Two workers share the files. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_state bald_par RunForward
open bald_input_types (InputSectionId ObjectFile)
namespace SweptFilesExample

local instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

abbrev header (flags : Std.U64) (link : Std.U32) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,flags,0#u64,0#u64,8#u64,link,0#u32,8#u64,0#u64⟩
abbrev slice {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (h.trans (by scalar_tac))
abbrev vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (h.trans (by scalar_tac))

abbrev first : ObjectFile :=
  ⟨toStr "",none,slice [],62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,
    slice [header 0#u64 0#u32,header 6#u64 0#u32,header 2#u64 0#u32,header 130#u64 2#u32],slice [],
    slice [],slice [],slice [],0#usize,none,(),slice [],(),0#usize,slice [],slice [],
    Array.repeat 17#usize 0#u32,slice [],slice [],slice [],slice [],0#u64,(),0#u64,false,(),false,true,false,false,slice [3#u32],slice [],slice [],none⟩
abbrev second : ObjectFile := { first with
  sections := slice [header 0#u64 0#u32,header 6#u64 0#u32], may_have_link_order := false, link_order_sections := slice [] }
abbrev files : Slice ObjectFile := slice [first,second]

/-- Sections 1 and 2 of the first file and section 1 of the second can go. -/
abbrev pre : bald_gc_pre.GcPre := ⟨vec [],vec [],vec [],vec [],vec [],vec [],vec [],vec [slice [6#u64],slice [2#u64]]⟩
/-- The bits of file 0 start at 0 and those of file 1 at 4. Only bit 1 is set. -/
abbrev live : Live := ⟨vec [0#u32,4#u32,6#u32],vec [((2#u64 : Std.U64),fun _ => 2#u64)],vec []⟩
abbrev before : Slice (Option (alloc.vec.Vec Bool)) := slice [none,some (vec [true,false])]
def two : Par := .mk (fun _ => .at 1 .whole .whole) (fun _ => 0) fun _ => .alone

theorem roomy {n : Nat} (few : n ≤ 100) : (n ≤ Std.Usize.max) = True := eq_true (few.trans (by scalar_tac))

theorem zipped {α β : Type} (z : rayon.iter.zip.Zip (rayon.slice.IterMut α) (rayon.slice.Iter β)) :
    Adapts.adapted (rayon.slice.IterMut α × rayon.slice.Iter β) z = (z,rayon.iter.zip.Zip.a) := rfl
theorem zipped' {α β : Type} (z : rayon.iter.zip.Zip (rayon.slice.Iter α) (rayon.slice.IterMut β)) :
    Adapts.adapted (rayon.slice.Iter α × rayon.slice.IterMut β) z = (z,rayon.iter.zip.Zip.b) := rfl
theorem counted {α β : Type} (z : rayon.iter.enumerate.Enumerate (rayon.iter.zip.Zip (rayon.slice.IterMut α) (rayon.slice.Iter β))) :
    Adapts.adapted (rayon.iter.zip.Zip (rayon.slice.IterMut α) (rayon.slice.Iter β)) z = (z,rayon.iter.enumerate.Enumerate.base) := rfl
theorem counted' {α β : Type} (z : rayon.iter.enumerate.Enumerate (rayon.iter.zip.Zip (rayon.slice.Iter α) (rayon.slice.IterMut β))) :
    Adapts.adapted (rayon.iter.zip.Zip (rayon.slice.Iter α) (rayon.slice.IterMut β)) z = (z,rayon.iter.enumerate.Enumerate.base) := rfl
theorem stores {α β : Type} {par q : Par} {l : List α} {h} {y : Slice β} {out : List α} (same : out.length = l.length) :
    Lends.put (Self := rayon.iter.enumerate.Enumerate (rayon.iter.zip.Zip (rayon.slice.IterMut α) (rayon.slice.Iter β))) ⟨⟨⟨par,.from l h⟩,⟨q,y⟩⟩⟩ out =
      ok ⟨⟨⟨par,.from out (same ▸ h)⟩,⟨q,y⟩⟩⟩ := by
  have len : out.length = (Slice.from l h).val.length := by rw [Slice.from_val]; exact same
  have : Lends.put (Self := rayon.slice.IterMut α) ⟨par,.from l h⟩ out = ok ⟨par,.from out (same ▸ h)⟩ := dite_eq_left len
  change (do let a ← (do let a ← Lends.put (Self := rayon.slice.IterMut α) ⟨par,.from l h⟩ out; ok _); ok _) = _
  rw [this,bind_tc_ok,bind_tc_ok]
theorem stores' {α β : Type} {par q : Par} {l : List α} {h} {y : Slice β} {out : List α} (same : out.length = l.length) :
    Lends.put (Self := rayon.iter.enumerate.Enumerate (rayon.iter.zip.Zip (rayon.slice.Iter β) (rayon.slice.IterMut α))) ⟨⟨⟨q,y⟩,⟨par,.from l h⟩⟩⟩ out =
      ok ⟨⟨⟨q,y⟩,⟨par,.from out (same ▸ h)⟩⟩⟩ := by
  have len : out.length = (Slice.from l h).val.length := by rw [Slice.from_val]; exact same
  have : Lends.put (Self := rayon.slice.IterMut α) ⟨par,.from l h⟩ out = ok ⟨par,.from out (same ▸ h)⟩ := dite_eq_left len
  change (do let a ← (do let a ← Lends.put (Self := rayon.slice.IterMut α) ⟨par,.from l h⟩ out; ok _); ok _) = _
  rw [this,bind_tc_ok,bind_tc_ok]

theorem ones : core.num.U64.count_ones 6#u64 = 2#u32 ∧ core.num.U64.count_ones 2#u64 = 1#u32 := by
  constructor <;> exact UScalar.eq_of_val_eq (by simp [core.num.U64.count_ones]; rfl)
set_option maxRecDepth 10000 in
theorem zeros : core.num.U64.trailing_zeros 6#u64 = 1#u32 ∧ core.num.U64.trailing_zeros 4#u64 = 2#u32 ∧ core.num.U64.trailing_zeros 2#u64 = 1#u32 := by decide

theorem is {α : Type} {l : List α} {h} : (Slice.from l h).val = l := Slice.from_val _ _
theorem is' {α : Type} {l : List α} {h} : (alloc.vec.Vec.from l h).val = l := Slice.from_val _ _

/-- The marks hold bit 1, and nothing changes them now. -/
theorem views : LiveMark.Views live {1} {1} where
  load i h b low := by
    have : i = 0 := by rw [is'] at h; simpa using h
    subst this
    simp only [is',List.getElem_cons_zero,Set.mem_singleton_iff]
    revert b; decide
  modify i h _ b low := by
    have : i = 0 := by rw [is'] at h; simpa using h
    subst this
    simp only [is',List.getElem_cons_zero,Set.mem_singleton_iff]
    revert b; decide

theorem valid (s : InputSectionId) (h : s = ⟨0#u32,1#u32⟩ ∨ s = ⟨0#u32,2#u32⟩ ∨ s = ⟨1#u32,1#u32⟩ ∨ s = ⟨0#u32,3#u32⟩) : LiveMark.Valid live s := by
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      simp only [LiveMark.place,is']
      decide

theorem got (s : InputSectionId) (h : s = ⟨0#u32,1#u32⟩ ∨ s = ⟨0#u32,2#u32⟩ ∨ s = ⟨1#u32,1#u32⟩ ∨ s = ⟨0#u32,3#u32⟩) (b : Bool) (same : b = true ↔ LiveMark.place live s ∈ ({1} : Set Nat)) :
    Live.get live s = ok b := by
  obtain ⟨c,run,sees⟩ := LiveMark.get_sees live s (valid s h) _ _ views
  rw [run]
  exact congrArg ok (Bool.eq_iff_iff.mpr (sees.trans same.symm))
theorem marked {h1 h2 h3} : Live.get ⟨⟨.from [0#u32,4#u32,6#u32] h1⟩,⟨.from [((2#u64 : Std.U64),fun _ => 2#u64)] h2⟩,⟨.from [] h3⟩⟩ ⟨0#u32,1#u32⟩ = ok true := got _ (by simp) _ (by simp only [LiveMark.place,is']; decide)
theorem unmarked {h1 h2 h3} : Live.get ⟨⟨.from [0#u32,4#u32,6#u32] h1⟩,⟨.from [((2#u64 : Std.U64),fun _ => 2#u64)] h2⟩,⟨.from [] h3⟩⟩ ⟨0#u32,2#u32⟩ = ok false := got _ (by simp) _ (by simp only [LiveMark.place,is']; decide)
theorem unmarked' {h1 h2 h3} : Live.get ⟨⟨.from [0#u32,4#u32,6#u32] h1⟩,⟨.from [((2#u64 : Std.U64),fun _ => 2#u64)] h2⟩,⟨.from [] h3⟩⟩ ⟨1#u32,1#u32⟩ = ok false := got _ (by simp) _ (by simp only [LiveMark.place,is']; decide)
theorem unmarked'' {h1 h2 h3} : Live.get ⟨⟨.from [0#u32,4#u32,6#u32] h1⟩,⟨.from [((2#u64 : Std.U64),fun _ => 2#u64)] h2⟩,⟨.from [] h3⟩⟩ ⟨0#u32,3#u32⟩ = ok false := got _ (by simp) _ (by simp only [LiveMark.place,is']; decide)

theorem row {a b : Nat} {ha hb} (h : a*b < 2^32) : Std.Usize.wrapping_mul (num .Usize a ha) (num .Usize b hb) = num .Usize (a*b) (below_two (Nat.le_of_lt_succ h)) := by
  refine UScalar.eq_of_val_eq ?_
  have := UScalar.wrapping_mul_val_eq (num .Usize a ha) (num .Usize b hb)
  simp only [UScalar.ofNatCore_val_eq] at this ⊢
  exact this.trans (Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact below_two (Nat.le_of_lt_succ h)))
theorem plus {a b : Nat} {ha hb} (h : a+b < 2^32) : Std.U32.wrapping_add (num .U32 a ha) (num .U32 b hb) = num .U32 (a+b) h := by
  refine UScalar.eq_of_val_eq ?_
  have := UScalar.wrapping_add_val_eq (num .U32 a ha) (num .U32 b hb)
  simp only [UScalar.ofNatCore_val_eq] at this ⊢
  exact this.trans (Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact h))

/-- The masks between the two passes. -/
abbrev between : Slice (Option (alloc.vec.Vec Bool)) := slice [some (vec [false,false,true,false]),some (vec [true,true])]

theorem ran : sweep_pre two pre live files before = ok ((3#usize,2#usize),between) := by
  set_option maxRecDepth 100000 in
  forward [row,plus,two,files,first,second,pre,live,before,between,slice,vec,header,roomy,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,U32.rMax,zipped,counted,stores,
      ones,zeros,marked,unmarked,unmarked']
  rfl

theorem ran' : ∃ lost after, sweep_link_order two files between live = ok (lost,after) := by
  refine ⟨?_,?_,?_⟩
  rotate_left 2
  · set_option maxRecDepth 100000 in
    forward [row,plus,two,files,first,second,live,between,slice,vec,header,roomy,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,U32.rMax,zipped',counted',stores',
      marked,unmarked,unmarked',unmarked'']
    constructor <;> rfl
theorem candidates (n : Nat) : DenseRank.bit (slice [6#u64]).val n = true ↔ n = 1 ∨ n = 2 := by
  rw [is]
  by_cases low : n < 64
  · revert n; decide
  · simp only [DenseRank.bit]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp; omega

/-- **What the sweep leaves of the first file**: section 1 has a mark and stays. Section 2 has none and goes, and so does section 3, which describes it. -/
theorem left_ : ∃ mask after lost, sweep_link_order two files between live = ok (lost,after) ∧ after.val[0]? = some mask ∧
    ∀ n, LinkOrderSweep.Has (SweptFiles.bits mask) n ↔ n = 2 ∨ n = 3 := by
  obtain ⟨m,at_,sized,one⟩ := SweptFiles.swept_exact ran views (file := 0#u32) (obj := first) (mask := none) (words := slice [6#u64]) (by rw [is]; rfl) (by rw [is]; rfl)
    (by rw [is']; rfl) (fun _ h => by cases h) (by rw [is]; decide) (fun n h => by
      rw [is]
      rcases (candidates n).mp h with rfl | rfl
      · exact ⟨by decide,valid _ (.inl rfl)⟩
      · exact ⟨by decide,valid _ (.inr (.inl rfl))⟩)
  obtain ⟨lost,after,run⟩ := ran'
  obtain ⟨mask,there,two_⟩ := SweptFiles.followed_exact run (k := 0) (obj := first) (by rw [is]; rfl) at_ sized (fun h => by cases h)
  refine ⟨mask,after,lost,run,there,fun n => ?_⟩
  have gone (n) : LinkOrderSweep.Has (SweptFiles.bits m) n ↔ n = 2 := by
    rw [one,candidates]
    have none_ : ¬LinkOrderSweep.Has (SweptFiles.bits none) n := by simp [LinkOrderSweep.Has,SweptFiles.bits]
    simp only [none_,false_or]
    constructor
    · rintro ⟨rfl | rfl,free⟩
      · exact absurd (by simp only [LiveMark.place,is']; decide) free
      · rfl
    · rintro rfl
      exact ⟨.inr rfl,by simp only [LiveMark.place,is']; decide⟩
  have owner (n) : LinkOrderSweep.owner first.sections.val n = if n = 3 then some 2 else none := by
    rw [is]
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => rfl
  rw [two_]
  constructor
  · intro g
    cases g with
    | first h => exact .inl ((gone n).mp h)
    | follows o _ =>
      rw [owner] at o
      split at o
      · rename_i h; exact .inr h
      · cases o
  · rintro (rfl | rfl)
    · exact .first ((gone 2).mpr rfl)
    · exact .follows (o := 2) (by rw [owner]; rfl) (.first ((gone 2).mpr rfl))

#print axioms left_
end SweptFilesExample

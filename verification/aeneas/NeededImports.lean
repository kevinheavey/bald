import PeImportSelection
import PartialLoop
import ParseRun
import PeParts
import SpelledOrder
import ImportGranted

/-! **Which imports a link has.** Each is a record of an import library and comes once, and those for DLLs that are loaded late are apart. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import_selection
open bald_coff_archive (ShortImport)
open chosen (Chosen)
open PartialLoop (bound pushed returns next_element)
open ParseRun (same)
namespace NeededImports
set_option linter.unusedSimpArgs false

abbrev Name := bstr.bstring.BString
abbrev Needed := bald_pe_import_selection.bald_pe_import.Needed

theorem same_name {a b : Name} : a = b ↔ a.bytes.val = b.bytes.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases a; cases b
    congr 1
    exact alloc.vec.Vec.ext _ _ h

instance : DecidableEq Name := fun _ _ => decidable_of_iff _ same_name.symm

private theorem name_eq (a b : Name) : bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  change bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = _
  unfold bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq
  have whole (v : alloc.vec.Vec Std.U8) : ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v () = ok w ∧ w.val = v.val :=
    ⟨v.slice,by simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index,bind_ok],rfl⟩
  obtain ⟨x,one,xv⟩ := whole a.bytes
  obtain ⟨y,two,yv⟩ := whole b.bytes
  simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bind_ok,one,two]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,xv,yv]
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  rw [ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff,same_name])

private theorem name_clone (a : Name) : bstr.bstring.BString.Insts.CoreCloneClone.clone a = ok a := by
  obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := a.bytes.slice) (fun _ _ => rfl))
  subst e
  simp [bstr.bstring.BString.Insts.CoreCloneClone.clone,alloc.vec.CloneVec.clone,run]

private theorem seen_ok {s : std.collections.hash.set.HashSet Name} {k : Name} {b : Bool}
    (run : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Name) bstr.bstring.BString.Insts.CoreCmpEq s k = ok b) : b = true ↔ k ∈ s.keys := by
  have h := same ((std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Name) bstr.bstring.BString.Insts.CoreCmpEq s k id (fun _ _ => rfl)
    fun x => name_eq x k).symm.trans run)
  rw [← h]
  exact (@decide_eq_true_iff _ (_)).trans (by rw [List.map_id])

private theorem insert_ok {s t : std.collections.hash.set.HashSet Name} {k : Name} {b : Bool} (new : k ∉ s.keys)
    (run : std.collections.hash.set.HashSet.insert bstr.bstring.BString.Insts.CoreCmpEq s k = ok (b,t)) : t.keys = k :: s.keys := by
  have search : ∀ l : List Name, k ∉ l → std.collections.hash.set.search (core.borrow.Borrow.Blanket Name) bstr.bstring.BString.Insts.CoreCmpEq k l = ok false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro no
      have borrow : core.borrow.Borrow.Blanket.borrow a = ok a := rfl
      have ne : a ≠ k := fun h => no (by simp [h])
      have rest : k ∉ l := fun h => no (List.mem_cons_of_mem _ h)
      have call : bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a k = ok (decide (a = k)) := name_eq a k
      simp [std.collections.hash.set.search,borrow,call,ne,ih rest]
  unfold std.collections.hash.set.HashSet.insert at run
  rw [search _ new,bind_tc_ok] at run
  cases same run
  rfl

/-! ## One import after another -/

/-- The row of the import table for a record. -/
def row (i : ShortImport) : Needed := ⟨i.dll,i.name,i.import_name,i.ordinal_or_hint,decide (i.name_type.val = 0)⟩

private theorem row_ok {i : ShortImport} {n} (ran : chosen.needed i = ok n) : n = row i := by
  unfold chosen.needed at ran
  simp only [name_clone,bind_ok,bind_tc_ok] at ran
  obtain ⟨o,number,ran⟩ := bound ran
  rw [← same ran]
  unfold bald_coff_archive.ShortImport.ordinal at number
  obtain ⟨t,wide,number⟩ := bound number
  have wide : t.val = i.name_type.val := by
    rw [← same wide]
    change (i.name_type.bv.setWidth 16).toNat = i.name_type.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.name_type.bv.isLt (by decide))
  have zero : (t = bald_coff_archive.IMPORT_NAME_ORDINAL) ↔ i.name_type.val = 0 := by
    rw [← wide]
    unfold bald_coff_archive.IMPORT_NAME_ORDINAL
    constructor
    · rintro rfl; rfl
    · intro h; scalar_tac
  unfold row
  congr 1
  unfold core.bool.Bool.then_some at number
  by_cases h : i.name_type.val = 0
  · simp only [zero.mpr h,decide_true,ite_true] at number
    rw [← same number]
    simp [h]
  · simp only [mt zero.mp h,decide_false,Bool.false_eq_true,ite_false] at number
    rw [← same number]
    simp [h]

/-- What was found so far: rows of records, and no symbol twice. `seen` is as the list. -/
structure Kept (records : ShortImport → Prop) (c : Chosen) : Prop where
  rows : ∀ n ∈ c.needed.val, ∃ i, records i ∧ n = row i
  once : c.needed.val.Pairwise fun a b => a.symbol ≠ b.symbol
  seen : ∀ k, k ∈ c.needed_seen.keys ↔ ∃ n ∈ c.needed.val, n.symbol = k
  thunks_once : c.thunk_symbols.val.Nodup
  thunks_seen : ∀ k, k ∈ c.thunk_seen.keys ↔ k ∈ c.thunk_symbols.val

theorem thunk_ok {records : ShortImport → Prop} {c c' : Chosen} {k : Name} (h : Kept records c) (ran : chosen.Chosen.add_thunk c k = ok c') :
    Kept records c' ∧ c'.needed = c.needed ∧ ∀ s, s ∈ c'.thunk_symbols.val ↔ s ∈ c.thunk_symbols.val ∨ s = k := by
  unfold chosen.Chosen.add_thunk at ran
  obtain ⟨b,asked,ran⟩ := bound ran
  have asked := seen_ok asked
  cases b with
  | true =>
    cases same ran
    have there := (h.thunks_seen k).mp (asked.mp rfl)
    exact ⟨h,rfl,fun s => ⟨.inl,fun at_ => at_.elim id fun e => e ▸ there⟩⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,name_clone,bind_ok,bind_tc_ok] at ran
    have new : k ∉ c.thunk_seen.keys := fun mem => by simpa using asked.mpr mem
    obtain ⟨⟨b,hs⟩,stored,ran⟩ := bound ran
    have stored := insert_ok new stored
    obtain ⟨v,push,ran⟩ := bound ran
    have push := pushed _ push
    cases same ran
    have new' : k ∉ c.thunk_symbols.val := fun mem => new ((h.thunks_seen k).mpr mem)
    refine ⟨⟨h.rows,h.once,h.seen,?_,fun s => ?_⟩,rfl,fun s => ?_⟩
    · dsimp only
      rw [push]
      exact List.nodup_append.mpr ⟨h.thunks_once,by simp,by simp only [List.mem_singleton]; rintro a mem b rfl rfl; exact new' mem⟩
    · dsimp only
      rw [stored,push,List.mem_cons,List.mem_append,List.mem_singleton,h.thunks_seen]
      exact or_comm
    · dsimp only
      rw [push,List.mem_append,List.mem_singleton]

/-- **A record that something uses is there from then on**, and a thunk if its function is called by name. -/
theorem add_ok {records : ShortImport → Prop} {c c' : Chosen} {i : ShortImport} {slot : Bool} (h : Kept records c) (from_ : records i)
    (ran : chosen.Chosen.add c i slot = ok c') : Kept records c' ∧ (∃ n ∈ c'.needed.val, n.symbol = i.name) ∧
      (∀ n ∈ c.needed.val, n ∈ c'.needed.val) ∧
      ∀ s, s ∈ c'.thunk_symbols.val ↔ s ∈ c.thunk_symbols.val ∨ s = i.name ∧ slot = false ∧ i.import_type.val = 0 := by
  unfold chosen.Chosen.add at ran
  obtain ⟨b,asked,ran⟩ := bound ran
  have asked := seen_ok asked
  obtain ⟨⟨v,hs⟩,made,ran⟩ := bound ran
  have step : Kept records {c with needed := v, needed_seen := hs} ∧ (∃ n ∈ v.val, n.symbol = i.name) ∧ ∀ n ∈ c.needed.val, n ∈ v.val := by
    cases b with
    | true =>
      cases same made
      exact ⟨h,(h.seen _).mp (asked.mp rfl),fun _ mem => mem⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,name_clone,bind_ok,bind_tc_ok] at made
      have new : i.name ∉ c.needed_seen.keys := fun mem => by simpa using asked.mpr mem
      obtain ⟨⟨b,hs'⟩,stored,made⟩ := bound made
      have stored := insert_ok new stored
      obtain ⟨n,built,made⟩ := bound made
      have built := row_ok built
      obtain ⟨w,push,made⟩ := bound made
      have push := pushed _ push
      cases same made
      refine ⟨⟨fun m mem => ?_,?_,fun k => ?_,h.thunks_once,h.thunks_seen⟩,⟨n,by rw [push]; simp,by rw [built]; rfl⟩,fun m mem => by rw [push]; simp [mem]⟩
      · dsimp only at mem
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h.rows m mem
        · rw [List.mem_singleton.mp mem]; exact ⟨i,from_,built⟩
      · dsimp only
        rw [push]
        refine List.pairwise_append.mpr ⟨h.once,by simp,fun a ma b mb => ?_⟩
        rw [List.mem_singleton.mp mb,built]
        exact fun eq => new ((h.seen _).mpr ⟨a,ma,eq⟩)
      · dsimp only
        rw [stored,push,List.mem_cons,h.seen]
        constructor
        · rintro (rfl | ⟨m,mem,rfl⟩)
          · exact ⟨n,by simp,by rw [built]; rfl⟩
          · exact ⟨m,by simp [mem],rfl⟩
        · rintro ⟨m,mem,rfl⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact .inr ⟨m,mem,rfl⟩
          · rw [List.mem_singleton.mp mem,built]; exact .inl rfl
  obtain ⟨kept,there,old⟩ := step
  cases slot with
  | true => cases same ran; exact ⟨kept,there,old,fun s => by simp⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    split at ran
    · rename_i code
      obtain ⟨kept',needed_,thunks⟩ := thunk_ok kept ran
      have zero : i.import_type.val = 0 := by rw [code]; simp [bald_coff_archive.IMPORT_TYPE_CODE]
      exact ⟨kept',by rw [needed_]; exact there,by rw [needed_]; exact old,fun s => by rw [thunks]; simp [zero]⟩
    · rename_i code
      cases same ran
      have no : i.import_type.val ≠ 0 := fun h => code (by unfold bald_coff_archive.IMPORT_TYPE_CODE; scalar_tac)
      exact ⟨kept,there,old,fun s => by simp [no]⟩

/-! ## DLLs that are loaded late -/

/-- The option names this DLL, whose case doesn't count. -/
def Late (late : List String) (n : Needed) : Prop :=
  ∃ s ∈ late, ImportGroups.lower (alloc.string.String.bytes s) = ImportGroups.lower n.dll.bytes.val

private theorem late_ok {dll : Slice Std.U8} {late : Slice String} {b : Bool} (ran : chosen.is_late dll late = ok b) :
    b = true ↔ ∃ s ∈ late.val, ImportGroups.lower (alloc.string.String.bytes s) = ImportGroups.lower dll.val := by
  unfold chosen.is_late at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold chosen.is_late_loop at ran
  refine returns (fun it => it.slice = late ∧ ∀ s ∈ late.val.take it.i, ¬ImportGroups.lower (alloc.string.String.bytes s) = ImportGroups.lower dll.val)
    (fun b => b = true ↔ ∃ s ∈ late.val, ImportGroups.lower (alloc.string.String.bytes s) = ImportGroups.lower dll.val) ?_ ⟨rfl,by simp⟩ ran
  rintro it r ⟨whole,none_⟩ ran
  unfold chosen.is_late_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    have over := (stop rfl).1
    rw [whole] at over
    rw [List.take_of_length_le over] at none_
    simpa using none_
  | some s =>
    obtain ⟨here,more⟩ := go s rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨t,letters,ran⟩ := bound ran
    have letters := alloc.string.String.bytes_of_borrow letters
    obtain ⟨c,compared,ran⟩ := bound ran
    have compared : c = true ↔ ImportGroups.lower (alloc.string.String.bytes s) = ImportGroups.lower dll.val := by
      rw [← same compared,letters]
      exact decide_eq_true_iff
    cases c with
    | true => cases same ran; exact ⟨fun _ => ⟨s,List.mem_of_getElem? here,compared.mp rfl⟩,fun _ => rfl⟩
    | false =>
      cases same ran
      refine ⟨same_.trans whole,?_⟩
      rw [more,List.take_succ_eq_append_getElem lt,is]
      intro x mem
      rcases List.mem_append.mp mem with mem | mem
      · exact none_ x mem
      · rw [List.mem_singleton.mp mem]
        exact fun h => by simpa using compared.mpr h

open Classical in
/-- **Each import goes to one of the two lists**, in the order that they had. -/
theorem split_ok {needed : alloc.vec.Vec Needed} {late : Slice String} {delayed early} (ran : chosen.split_late needed late = ok (delayed,early)) :
    delayed.val = needed.val.filter (fun n => decide (Late late.val n)) ∧ early.val = needed.val.filter fun n => decide (¬Late late.val n) := by
  unfold chosen.split_late at ran
  obtain ⟨it,e,ran⟩ := bound ran
  unfold chosen.split_late_loop at ran
  refine returns (fun s => ∃ done, needed.val = done ++ s.1.val ∧ s.2.1.val = done.filter (fun n => decide (Late late.val n)) ∧
      s.2.2.val = done.filter fun n => decide (¬Late late.val n))
    (fun r => r.1.val = needed.val.filter (fun n => decide (Late late.val n)) ∧ r.2.val = needed.val.filter fun n => decide (¬Late late.val n)) ?_
    ⟨[],by cases same e; rfl,by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩ ran
  rintro ⟨it,ds,es⟩ r ⟨done_,whole,one,two⟩ ran
  dsimp only at whole one two
  unfold chosen.split_late_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  unfold alloc.vec.into_iter.IteratorIntoIter.next at took
  split at took
  · rename_i none_
    cases same took
    cases same ran
    rw [none_,List.append_nil] at whole
    rw [whole]
    exact ⟨one,two⟩
  · rename_i n rest some_
    cases same took
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨b,asked,ran⟩ := bound ran
    have asked : b = true ↔ Late late.val n := by
      have := late_ok asked
      rwa [show (alloc.vec.Vec.deref n.dll.bytes).val = n.dll.bytes.val from PeBytes.viewed _] at this
    have whole' : needed.val = (done_ ++ [n]) ++ rest := by rw [whole,some_]; simp
    cases b with
    | true =>
      have is : Late late.val n := asked.mp rfl
      obtain ⟨ds',push,ran⟩ := bound ran
      cases same ran
      exact ⟨done_ ++ [n],by rw [whole']; simp,by dsimp only; rw [pushed _ push,one]; simp [is],by dsimp only; rw [two]; simp [is]⟩
    | false =>
      have no : ¬Late late.val n := fun h => by simpa using asked.mpr h
      obtain ⟨es',push,ran⟩ := bound ran
      cases same ran
      exact ⟨done_ ++ [n],by rw [whole']; simp,by dsimp only; rw [one]; simp [no],by dsimp only; rw [pushed _ push,two]; simp [no]⟩

#print axioms split_ok
#print axioms add_ok
#print axioms thunk_ok
end NeededImports

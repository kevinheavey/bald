import ArgsState
import Straight

/-! The addresses that `-Ttext`, `-Tdata`, `-Tbss` and `--section-start` give to sections. -/
open Aeneas Aeneas.Std Result
namespace bald_args_state
open bald_layout_control (ShortSection InvalidSectionAddress)
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str
variable {σ : Type} [Foreign σ]

inductive Start where
  /-- `-Ttext=ADDRESS` and its relatives, with the operand's value or its error. -/
  | short (s : ShortSection) (address : core.result.Result Std.U64 InvalidSectionAddress)
  /-- `--section-start=NAME=ADDRESS` -/
  | named (sect : String) (address : Std.U64)

def title : ShortSection → String
  | .Text => ".text"
  | .Data => ".data"
  | .Bss => ".bss"

def Start.apply (lld : Bool) (l : ElfLayoutState) : Start → Result ElfLayoutState
  | .short s address => do let (_,l) ← l.set_short_section_start s address lld; ok l
  | .named sect address => l.set_section_start (sect,address) lld

/-- The operands of one short option, in order. -/
def operands (starts : List Start) (s : ShortSection) : List (core.result.Result Std.U64 InvalidSectionAddress) :=
  starts.filterMap fun | .short t address => if title t = title s then some address else none | .named .. => none

def valid : core.result.Result Std.U64 InvalidSectionAddress → Option Std.U64
  | .Ok address => some address
  | .Err _ => none

/-- Every valid address given to a section under either spelling, in order. -/
def given (starts : List Start) (sect : String) : List Std.U64 :=
  starts.filterMap fun
    | .short t address => if title t = sect then valid address else none
    | .named other address => if other = sect then some address else none

/-- The short option that names a section, if any does. -/
def own (sect : String) : Option ShortSection := ([.Text,.Data,.Bss] : List ShortSection).find? (title · = sect)

/-- The last valid short option. LLD puts it before any `--section-start`. -/
def shortest (starts : List Start) (sect : String) : Option Std.U64 :=
  (own sect).bind fun s => ((operands starts s).filterMap valid).getLast?

def address (lld : Bool) (starts : List Start) (sect : String) : Option Std.U64 :=
  if lld then (shortest starts sect).or (given starts sect).getLast? else (given starts sect).getLast?

/-- A short option's last operand, if it was invalid. -/
def broken (starts : List Start) (s : ShortSection) : Option InvalidSectionAddress :=
  match (operands starts s).getLast? with
  | some (.Err e) => some e
  | _ => none

def look (l : List (String × Std.U64)) (sect : String) : Option Std.U64 := (l.find? (·.1 = sect)).map (·.2)

private def slot : ShortSection → Std.Usize
  | .Text => 0#usize
  | .Data => 1#usize
  | .Bss => 2#usize

private theorem look_cons (p : String × Std.U64) (l : List (String × Std.U64)) (sect : String) :
    look (p :: l) sect = if p.1 = sect then some p.2 else look l sect := by
  by_cases h : p.1 = sect <;> simp [look,List.find?_cons,h]

private theorem look_append (sect : String) (a : Std.U64) (l : List (String × Std.U64)) (new : ∀ p ∈ l, p.1 ≠ sect) (other : String) :
    look (l ++ [(sect,a)]) other = if other = sect then some a else look l other := by
  induction l with
  | nil =>
    rw [List.nil_append,look_cons]
    by_cases h : other = sect <;> simp [h,Ne.symm,look,eq_comm]
  | cons p l ih =>
    have here := new p (by simp)
    rw [List.cons_append,look_cons,look_cons,ih fun q mem => new q (by simp [mem])]
    by_cases h : p.1 = other
    · have : other ≠ sect := h ▸ here
      simp [h,this]
    · simp [h]

private theorem look_set (sect : String) (a : Std.U64) (l : List (String × Std.U64)) : ∀ (n : Nat) (h : n < l.length), l[n].1 = sect →
    (∀ m (_ : m < n), l[m].1 ≠ sect) → ∀ other, look (l.set n (sect,a)) other = if other = sect then some a else look l other := by
  induction l with
  | nil => intro n h; simp at h
  | cons p l ih =>
    intro n h there before other
    cases n with
    | zero =>
      have there : p.1 = sect := there
      rw [List.set_cons_zero,look_cons,look_cons]
      by_cases e : other = sect
      · simp [e]
      · have : ¬ sect = other := fun h => e h.symm
        simp [e,there,this]
    | succ n =>
      have here : p.1 ≠ sect := before 0 (Nat.succ_pos n)
      rw [List.set_cons_succ,look_cons,look_cons,ih n (by simpa using h) (by simpa using there) (fun m less => by
        simpa using before (m + 1) (by omega))]
      by_cases e : p.1 = other
      · have : other ≠ sect := e ▸ here
        simp [e,this]
      · simp [e]

private theorem located (v : alloc.vec.Vec (String × Std.U64)) (sect : String) : ∃ r it,
    core.slice.iter.IteratorSliceIter.position
      ElfLayoutState.store_section_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairStringU64Bool
      ⟨alloc.vec.Vec.deref v,0⟩ sect = ok (r,it) ∧
    match r with
    | none => ∀ p ∈ v.val, p.1 ≠ sect
    | some n => (v.val[n.val]?).map (·.1) = some sect ∧ ∀ m < n.val, (v.val[m]?).map (·.1) ≠ some sect := by
  have search := core.slice.iter.IteratorSliceIter.position_eq
    ElfLayoutState.store_section_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairStringU64Bool
    sect (fun p => decide (p.1 = sect)) (fun (n,_) => by
      simp [ElfLayoutState.store_section_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairStringU64Bool,
        ElfLayoutState.store_section_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairStringU64Bool.call_mut,
        alloc.string.String.Insts.CoreCmpPartialEqString.eq]) (alloc.vec.Vec.deref v)
  have same : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  generalize alloc.vec.Vec.deref v = s at search same ⊢
  rw [search,← same]
  by_cases found : s.val.findIdx (fun p => decide (p.1 = sect)) < s.val.length
  · refine ⟨some _,_,dite_eq_left found,?_⟩
    have value : (Usize.ofNatCore (s.val.findIdx fun p => decide (p.1 = sect)) (by have := s.property; scalar_tac)).val =
        s.val.findIdx fun p => decide (p.1 = sect) := by simp
    refine ⟨?_,fun m less => ?_⟩
    · have here := List.findIdx_getElem (w := found)
      rw [value,List.getElem?_eq_getElem found]
      simpa using here
    · rw [value] at less
      have here := List.not_of_lt_findIdx less
      rw [List.getElem?_eq_getElem (Nat.lt_trans less found)]
      simpa using here
  · refine ⟨none,_,dite_eq_right found,fun p mem h => found (List.findIdx_lt_length_of_exists ⟨p,mem,by simpa using h⟩)⟩

private theorem stored (l : ElfLayoutState) (sect : String) (a : Std.U64) (room : l.args.section_start.val.length < Usize.max) :
    ∃ l', ElfLayoutState.store_section_start l (sect,a) = ok l' ∧
      (∀ other, look l'.args.section_start.val other = if other = sect then some a else look l.args.section_start.val other) ∧
      l'.args.section_start.val.length ≤ l.args.section_start.val.length + 1 ∧
      l'.args.control.short_segment_starts = l.args.control.short_segment_starts ∧ l'.short_address_errors = l.short_address_errors := by
  obtain ⟨r,it,search,is⟩ := located l.args.section_start sect
  have shape : ElfLayoutState.store_section_start l (sect,a) = (match r with
      | none => do
        let starts ← alloc.vec.Vec.push l.args.section_start (sect,a)
        ok { l with args := { l.args with section_start := starts } }
      | some n => do
        let ((s,_),back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (String × Std.U64)) l.args.section_start n
        ok { l with args := { l.args with section_start := back (s,a) } }) := by
    unfold ElfLayoutState.store_section_start
    simp only [core.slice.Slice.iter,bind_ok,bind_tc_ok,uncurry,search]
    cases r <;> rfl
  rw [shape]
  cases r with
  | none =>
    obtain ⟨v,run,grown⟩ := Straight.result (alloc.vec.Vec.push_spec l.args.section_start (sect,a) room)
    exact ⟨{ l with args := { l.args with section_start := v } },by simp only [bind_ok,bind_tc_ok,uncurry,run],
      fun other => by simp only [grown]; exact look_append sect a _ is other,by simp [grown],rfl,rfl⟩
  | some n =>
    obtain ⟨there,before⟩ := is
    have inside : n.val < l.args.section_start.val.length := by
      by_contra past
      simp [List.getElem?_eq_none (Nat.le_of_not_lt past)] at there
    have there : l.args.section_start.val[n.val].1 = sect := by simpa [List.getElem?_eq_getElem inside] using there
    have before : ∀ m (_ : m < n.val), l.args.section_start.val[m].1 ≠ sect := fun m less => by
      simpa [List.getElem?_eq_getElem (Nat.lt_trans less inside)] using before m less
    obtain ⟨old,at_⟩ : ∃ old, l.args.section_start.val[n.val]? = some (sect,old) :=
      ⟨_,by rw [List.getElem?_eq_getElem inside,← there]⟩
    refine ⟨{ l with args := { l.args with section_start := l.args.section_start.set n (sect,a) } },?_,fun other => ?_,by simp,rfl,rfl⟩
    · simp only [bind_ok,bind_tc_ok,uncurry,alloc.vec.Vec.index_mut_slice_index]
      simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,at_]
    · simpa using look_set sect a _ n.val inside there before other

private theorem utf8 (s : String) (h) : (toStr s h).utf8 = s.toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Str.utf8,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  exact back x

private theorem owned (s : String) (h) : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s h) = ok s := by
  have bytes : (toStr s h).utf8 = s.toByteArray := utf8 s h
  unfold Str.utf8 at bytes
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from String.fromUTF8?
  simp only [bytes]
  rw [dite_eq_left (String.isValidUTF8 s)]
  rfl

private theorem named_is (s : ShortSection) : ∃ t, ShortSection.name s = ok t ∧ t.utf8 = (title s).toByteArray ∧
    alloc.string.String.Insts.CoreConvertFromShared0Str.from t = ok (title s) := by
  cases s <;> exact ⟨_,rfl,utf8 _ _,owned _ _⟩

private theorem distinct (s : ShortSection) (sect : String) (t : Str) (e : t.utf8 = (title s).toByteArray) (w : Str)
    (h : w.utf8 = sect.toByteArray) : decide (t = w) = decide (title s = sect) := by
  refine decide_eq_decide.mpr ⟨fun k => ?_,fun k => ?_⟩
  · subst k
    exact String.toByteArray_inj.mp (e.symm.trans h)
  · subst k
    have bytes := e.trans h.symm
    unfold Str.utf8 at bytes
    have lists : t.val.map (fun b => b.val.toUInt8) = w.val.map (fun b => b.val.toUInt8) := by simpa using bytes
    refine Slice.ext _ _ ((List.map_injective_iff.mpr ?_) lists)
    intro x y same
    apply UScalar.eq_of_val_eq
    have hx : x.val < 256 := x.bv.isLt
    have hy : y.val < 256 := y.bv.isLt
    have := congrArg UInt8.toNat same
    change (UInt8.ofNat x.val).toNat = (UInt8.ofNat y.val).toNat at this
    simpa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using this

private theorem from_name (sect : String) (fits : sect.toByteArray.size ≤ Usize.max) : ∃ w,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sect = ok w ∧ ShortSection.from_name w = ok (own sect) := by
  have length : (sect.toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8))).length ≤ Usize.max := by simpa using fits
  refine ⟨Slice.from _ length,?_,?_⟩
  · simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.Insts.CoreBorrowBorrowStr.borrow]
    exact dite_eq_left length
  · have h : Str.utf8 (Slice.from _ length) = sect.toByteArray := by
      apply ByteArray.ext
      apply Array.ext'
      have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
      simp only [Str.utf8,Slice.from_val,List.map_map,Function.comp_def]
      exact (List.map_congr_left fun x _ => back x).trans (List.map_id _)
    generalize Slice.from _ length = w at h ⊢
    obtain ⟨j,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofArray 3#usize
      ([.Text,.Data,.Bss] : List ShortSection)).find
        ShortSection.from_name.closure.Insts.CoreOpsFunctionFnMutTupleShared3ShortSectionBool w (title · = sect) (fun s _ => by
          obtain ⟨t,name_,e,_⟩ := named_is s
          simp only [ShortSection.from_name.closure.Insts.CoreOpsFunctionFnMutTupleShared3ShortSectionBool,
            ShortSection.from_name.closure.Insts.CoreOpsFunctionFnMutTupleShared3ShortSectionBool.call_mut,name_,bind_ok,bind_tc_ok,
            core.str.traits.PartialEqStr.eq]
          rw [distinct s sect t e w h])
    unfold ShortSection.from_name core.array.iter.IntoIter.into_iter
    have start : (Array.make 3#usize [ShortSection.Text,ShortSection.Data,ShortSection.Bss]).val = [.Text,.Data,.Bss] := by simp [Array.make]
    simp only [start,bind_ok,bind_tc_ok,run,uncurry,own]

private theorem last_push {α β : Type} (f : α → Option β) (l : List α) (x : α) :
    ((l ++ [x]).filterMap f).getLast? = (f x).or (l.filterMap f).getLast? := by
  cases h : f x <;> simp [List.filterMap_append,h]

private theorem own_title (s : ShortSection) : own (title s) = some s := by cases s <;> simp [own,title]

private theorem own_is {sect : String} {s : ShortSection} (h : own sect = some s) : title s = sect := by
  simpa using List.find?_some h

private theorem title_inj {s t : ShortSection} (h : title s = title t) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

private instance : DecidableEq ShortSection := fun a b => decidable_of_iff (title a = title b) ⟨title_inj,congrArg _⟩

private theorem index (s : ShortSection) : IScalar.hcast .Usize (Discriminant.read_discriminant s) = slot s := by
  cases s <;> simp only [slot,Discriminant.read_discriminant,ShortSection.read_discriminant] <;>
    apply UScalar.eq_of_val_eq <;> simp [IScalar.hcast_val_eq] <;>
    rcases System.Platform.numBits_eq with h | h <;> simp [h]

private theorem small (s : ShortSection) : (slot s).val < 3 := by cases s <;> decide

private theorem slots {s t : ShortSection} : (slot s).val = (slot t).val ↔ s = t := by
  cases s <;> cases t <;> simp [slot]

private theorem updated {α : Type} (v : Array α 3#usize) (s : ShortSection) (x : α) : Array.update v (slot s) x = ok (v.set (slot s) x) := by
  obtain ⟨w,run,is⟩ := Straight.result (Array.update_spec v (slot s) x (by have := small s; simpa using this))
  rw [run,is]

private theorem swapped {α : Type} (v : Array α 3#usize) (s : ShortSection) : ∃ o, Array.index_mut_usize v (slot s) = ok (o,v.set (slot s)) := by
  obtain ⟨⟨o,back⟩,run,_,is⟩ := Straight.result (Array.index_mut_usize_spec v (slot s) (by have := small s; simpa using this))
  exact ⟨o,by rw [run,is]⟩

private theorem taken {α : Type} (v : Array α 3#usize) (s : ShortSection) (x : α) (h : v.val[(slot s).val]? = some x) :
    Array.index_mut_usize v (slot s) = ok (x,v.set (slot s)) := by
  obtain ⟨⟨o,back⟩,run,at_,is⟩ := Straight.result (Array.index_mut_usize_spec v (slot s) (by have := small s; simpa using this))
  have there : v.val[(slot s).val]? = some o := by rw [at_]; exact List.getElem?_eq_getElem _
  obtain rfl : o = x := Option.some.inj (there.symm.trans h)
  rw [run,is]

private theorem fits_ (s : ShortSection) : massert (slot s < 3#usize) = ok () := by
  apply Straight.holds
  cases s <;> decide

/-- What one short option does to the three tables. -/
private theorem short_step (lld : Bool) (l : ElfLayoutState) (s : ShortSection) (r : core.result.Result Std.U64 InvalidSectionAddress)
    (room : l.args.section_start.val.length < Usize.max) :
    ∃ l', l.set_short_section_start s r lld = ok (match r with | .Ok _ => .Ok () | .Err e => if lld then .Ok () else .Err e,l') ∧
      (∀ sect, look l'.args.section_start.val sect = match r with
        | .Ok a => if sect = title s then some a else look l.args.section_start.val sect
        | .Err _ => look l.args.section_start.val sect) ∧
      l'.args.section_start.val.length ≤ l.args.section_start.val.length + 1 ∧
      l'.args.control.short_segment_starts.val = (match r with
        | .Ok a => l.args.control.short_segment_starts.val.set (slot s).val (some a)
        | .Err _ => l.args.control.short_segment_starts.val) ∧
      l'.short_address_errors.val = (match r with
        | .Ok _ => l.short_address_errors.val.set (slot s).val none
        | .Err e => if lld then l.short_address_errors.val.set (slot s).val (some e) else l.short_address_errors.val) := by
  obtain ⟨t,called,_,made⟩ := named_is s
  obtain ⟨o,swap⟩ := swapped l.short_address_errors s
  unfold ElfLayoutState.set_short_section_start
  cases r with
  | Ok a =>
    obtain ⟨l',run,is,short,shorts,errors⟩ := stored { l with
      args := { l.args with control := { l.args.control with
        short_segment_starts := l.args.control.short_segment_starts.set (slot s) (some a) } },
      short_address_errors := (l.short_address_errors.set (slot s) o).set (slot s) none } (title s) a room
    refine ⟨l',?_,is,short,by rw [shorts]; simp,by rw [errors]; simp⟩
    · simp only [index,lift,bind_ok,bind_tc_ok,fits_,swap,uncurry,updated,called,core.convert.IntoFrom.into,made]
      exact Straight.pass run _
  | Err e =>
    cases lld with
    | false =>
      refine ⟨l,?_,fun _ => rfl,by omega,rfl,by simp⟩
      simp [index,lift]
    | true =>
      refine ⟨{ l with short_address_errors := (l.short_address_errors.set (slot s) o).set (slot s) (some e) },?_,fun _ => rfl,by simp,rfl,by simp⟩
      simp only [index,lift,bind_ok,bind_tc_ok,ite_true,swap,uncurry,updated]
      rw [Straight.holds _ (by cases s <;> simp [slot])]
      simp only [bind_ok,bind_tc_ok]

private theorem named_step (lld : Bool) (l : ElfLayoutState) (sect : String) (a : Std.U64)
    (fits : sect.toByteArray.size ≤ Usize.max) (room : l.args.section_start.val.length < Usize.max) :
    ∃ l', l.set_section_start (sect,a) lld = ok l' ∧
      l'.args.section_start.val.length ≤ l.args.section_start.val.length + 1 ∧
      l'.args.control.short_segment_starts = l.args.control.short_segment_starts ∧
      l'.short_address_errors = l.short_address_errors ∧
      (∀ other, look l'.args.section_start.val other =
        if lld ∧ ((own sect).bind fun s => (l.args.control.short_segment_starts.val[(slot s).val]?).join).isSome then
          look l.args.section_start.val other
        else if other = sect then some a else look l.args.section_start.val other) := by
  obtain ⟨m,run,is,short,shorts,errors⟩ := stored l sect a room
  obtain ⟨w,text,search⟩ := from_name sect fits
  unfold ElfLayoutState.set_section_start
  cases lld with
  | false => exact ⟨m,run,short,shorts,errors,by simpa using is⟩
  | true =>
    cases mine : own sect with
    | none =>
      refine ⟨m,?_,short,shorts,errors,by simpa using is⟩
      simp only [uncurry,text,search,mine,bind_ok,bind_tc_ok,ite_true,run]
    | some s =>
      obtain ⟨o,seen,at_⟩ := Straight.result (Array.index_usize_spec l.args.control.short_segment_starts (slot s)
        (by have := small s; simpa using this))
      have there : l.args.control.short_segment_starts.val[(slot s).val]? = some o := by
        rw [at_]
        exact List.getElem?_eq_getElem _
      cases o with
      | none =>
        refine ⟨m,?_,short,shorts,errors,by simpa [there] using is⟩
        simp only [uncurry,text,search,mine,index,lift,seen,bind_ok,bind_tc_ok,ite_true,run,core.option.Option.is_some]
        simp [run]
      | some b =>
        refine ⟨l,?_,by omega,rfl,rfl,by simp [there]⟩
        simp only [uncurry,text,search,mine,index,lift,seen,bind_ok,bind_tc_ok,ite_true,core.option.Option.is_some]
        simp

private def one (s : ShortSection) : Start → Option (core.result.Result Std.U64 InvalidSectionAddress)
  | .short t address => if title t = title s then some address else none
  | .named .. => none

private theorem more (starts : List Start) (x : Start) (s : ShortSection) :
    operands (starts ++ [x]) s = operands starts s ++ (one s x).toList := by
  unfold operands
  rw [List.filterMap_append]
  congr 1

/-- What the three tables hold after some options. -/
structure Holds (lld : Bool) (starts : List Start) (l : ElfLayoutState) : Prop where
  places : ∀ sect, look l.args.section_start.val sect = address lld starts sect
  size : l.args.section_start.val.length ≤ starts.length
  shorts : ∀ s, l.args.control.short_segment_starts.val[(slot s).val]? = some ((operands starts s).filterMap valid).getLast?
  errors : ∀ s, l.short_address_errors.val[(slot s).val]? = some (if lld then broken starts s else none)

private theorem set_slot {α : Type} (v : Array α 3#usize) (s t : ShortSection) (x : α) :
    (v.val.set (slot s).val x)[(slot t).val]? = if s = t then some x else v.val[(slot t).val]? := by
  have h := small s
  have long : v.val.length = 3 := by simp
  by_cases e : s = t
  · subst e
    simp [long,h]
  · have : (slot s).val ≠ (slot t).val := fun k => e (slots.mp k)
    simp [List.getElem?_set_ne this,e]

private theorem given_more (starts : List Start) (x : Start) (sect : String) :
    (given (starts ++ [x]) sect).getLast? = (match x with
      | .short t r => if title t = sect then valid r else none
      | .named other a => if other = sect then some a else none).or (given starts sect).getLast? := by
  unfold given
  exact last_push _ _ _

private theorem next (lld : Bool) (starts : List Start) (x : Start) (l : ElfLayoutState) (h : Holds lld starts l)
    (fits : ∀ sect a, x = .named sect a → sect.toByteArray.size ≤ Usize.max) (room : starts.length < Usize.max) :
    ∃ l', x.apply lld l = ok l' ∧ Holds lld (starts ++ [x]) l' := by
  cases x with
  | short s r =>
    obtain ⟨l',run,places,size,shorts,errors⟩ := short_step lld l s r (Nat.lt_of_le_of_lt h.size room)
    refine ⟨l',by simp [Start.apply,run],fun sect => ?_,by simp; have := h.size; omega,fun t => ?_,fun t => ?_⟩
    · rw [places,h.places]
      unfold address shortest
      rw [given_more]
      cases mine : own sect with
      | none =>
        have other : title s ≠ sect := fun e => by simp [← e,own_title] at mine
        have other' : ¬ sect = title s := fun e => other e.symm
        cases r <;> simp [other,other',valid]
      | some t =>
        obtain rfl := own_is mine
        by_cases e : s = t
        · subst e
          cases r <;> cases lld <;> simp [more,one,valid,List.filterMap_append]
        · have other : ¬ title s = title t := fun k => e (title_inj k)
          have other' : ¬ title t = title s := fun k => other k.symm
          cases r <;> simp [other,other',more,one,valid]
    · rw [shorts,more,List.filterMap_append]
      cases r with
      | Ok a =>
        simp only [set_slot]
        by_cases e : s = t
        · subst e; simp [one,valid]
        · have other : ¬ title s = title t := fun k => e (title_inj k)
          simpa [e,one,other] using h.shorts t
      | Err e =>
        by_cases k : title s = title t <;> simpa [one,k,valid] using h.shorts t
    · rw [errors]
      unfold broken
      rw [more]
      cases r with
      | Ok a =>
        simp only [set_slot]
        by_cases e : s = t
        · subst e; cases lld <;> simp [one]
        · have other : ¬ title s = title t := fun k => e (title_inj k)
          simpa [e,one,other,broken] using h.errors t
      | Err bad =>
        cases lld with
        | false => simpa using h.errors t
        | true =>
          simp only [ite_true,set_slot]
          by_cases e : s = t
          · subst e; simp [one]
          · have other : ¬ title s = title t := fun k => e (title_inj k)
            simpa [e,one,other,broken] using h.errors t
  | named sect a =>
    obtain ⟨l',run,size,shorts,errors,places⟩ := named_step lld l sect a (fits _ _ rfl) (Nat.lt_of_le_of_lt h.size room)
    have none_ : ∀ s, operands (starts ++ [.named sect a]) s = operands starts s := fun s => by simp [more,one]
    refine ⟨l',run,fun other => ?_,by have := h.size; rw [List.length_append,List.length_singleton]; omega,fun t => ?_,fun t => ?_⟩
    · rw [places,h.places]
      unfold address shortest
      simp only [none_,given_more]
      cases lld with
      | false =>
        by_cases e : other = sect
        · simp [e]
        · have e' : ¬ sect = other := fun k => e k.symm
          simp [e,e']
      | true =>
        have known : ((own sect).bind fun s => (l.args.control.short_segment_starts.val[(slot s).val]?).join) =
            (own sect).bind fun s => ((operands starts s).filterMap valid).getLast? := by
          cases own sect with
          | none => rfl
          | some s => simp [h.shorts s]
        rw [known]
        by_cases e : other = sect
        · subst e
          cases (own other).bind fun s => ((operands starts s).filterMap valid).getLast? <;> simp
        · have e' : ¬ sect = other := fun k => e k.symm
          simp [e,e']
    · rw [shorts,none_]; exact h.shorts t
    · rw [errors]
      unfold broken
      simp only [none_]
      exact h.errors t

/-- A layout to which no option has given an address. -/
def Fresh (l : ElfLayoutState) : Prop :=
  l.args.section_start.val = [] ∧ l.args.control.short_segment_starts.val = [none,none,none] ∧
    l.short_address_errors.val = [none,none,none]

/-- Any options in any order. GNU ld takes the last address of a section under either spelling. LLD puts the last
valid short option first, and afterwards reports the first section in the order text, data, bss whose last short
operand was invalid. -/
theorem addresses (lld : Bool) (starts : List Start) (l : ElfLayoutState) (fresh : Fresh l)
    (fits : ∀ sect a, .named sect a ∈ starts → sect.toByteArray.size ≤ Usize.max) (room : starts.length ≤ Usize.max) :
    ∃ l' l'', starts.foldlM (Start.apply lld) l = ok l' ∧
      (∀ sect, look l'.args.section_start.val sect = address lld starts sect) ∧
      l'.check_short_section_starts = ok (match (if lld then
        ((broken starts .Text).or (broken starts .Data)).or (broken starts .Bss) else none) with
          | some e => .Err e | none => .Ok (),l'') := by
  have run : ∃ l', starts.foldlM (Start.apply lld) l = ok l' ∧ Holds lld starts l' := by
    induction starts using List.reverseRecOn with
    | nil =>
      obtain ⟨a,b,c⟩ := fresh
      refine ⟨l,rfl,fun sect => ?_,by simp [a],fun s => ?_,fun s => ?_⟩
      · rw [a]
        cases lld <;> cases h : own sect <;> simp [look,address,shortest,given,operands,h]
      · rw [b]; cases s <;> simp [slot,operands]
      · rw [c]; cases s <;> cases lld <;> simp [slot,operands,broken]
    | append_singleton starts x ih =>
      simp only [List.length_append,List.length_singleton] at room
      obtain ⟨m,run,holds⟩ := ih (fun sect a mem => fits sect a (by simp [mem])) (by omega)
      obtain ⟨l',step,holds⟩ := next lld starts x m holds (fun sect a e => fits sect a (by simp [e])) (by omega)
      refine ⟨l',?_,holds⟩
      rw [List.foldlM_append,run]
      simp [step]
  obtain ⟨l',run,holds⟩ := run
  have next_ : ∀ (v : Array (Option InvalidSectionAddress) 3#usize) (s t : ShortSection) x, s ≠ t → v.val[(slot t).val]? = some x →
      (v.set (slot s) none).val[(slot t).val]? = some x := by
    intro v s t x other h
    rw [Array.set_val_eq,set_slot,ite_eq_right other,h]
  have e0 := taken l'.short_address_errors .Text _ (holds.errors .Text)
  have e1 := taken (l'.short_address_errors.set (slot .Text) none) .Data _ (next_ _ _ _ _ (by decide) (holds.errors .Data))
  have e2 := taken ((l'.short_address_errors.set (slot .Text) none).set (slot .Data) none) .Bss _
    (next_ _ _ _ _ (by decide) (next_ _ _ _ _ (by decide) (holds.errors .Bss)))
  refine ⟨l',{ l' with short_address_errors := ((l'.short_address_errors.set (slot .Text) none).set (slot .Data) none).set (slot .Bss) none },
    run,holds.places,?_⟩
  simp only [slot] at e0 e1 e2
  simp only [ElfLayoutState.check_short_section_starts,slot,e0,e1,e2,bind_ok,bind_tc_ok,uncurry,core.option.Option.take]
  cases lld with
  | false => simp [core.option.Option.or]
  | true => cases broken starts .Text <;> cases broken starts .Data <;> cases broken starts .Bss <;> simp [core.option.Option.or]

/-- GNU ld refuses an invalid short operand where it stands, and changes nothing. LLD waits. -/
theorem refused (lld : Bool) (l : ElfLayoutState) (s : ShortSection) (r : core.result.Result Std.U64 InvalidSectionAddress)
    (room : l.args.section_start.val.length < Usize.max) :
    ∃ l', l.set_short_section_start s r lld = ok (match r with | .Ok _ => .Ok () | .Err e => if lld then .Ok () else .Err e,l') := by
  obtain ⟨l',run,_⟩ := short_step lld l s r room
  exact ⟨l',run⟩

/-- A layout to which no option has given an address. -/
def bare (l : ElfLayoutState (σ := σ)) : ElfLayoutState (σ := σ) :=
  {l with
    args := {l.args with section_start := .new _, control := {l.args.control with short_segment_starts := Array.make 3#usize [none,none,none]}}
    short_address_errors := Array.make 3#usize [none,none,none]}

/-- `-Ttext=0x2000 --section-start=.text=0x1000 -Tdata=x`, where LLD takes the short option and refuses the last. -/
theorem starts_example (l : ElfLayoutState (σ := σ)) (e : InvalidSectionAddress) : ∃ l' l'',
    [Start.short .Text (.Ok 0x2000#u64),.named ".text" 0x1000#u64,.short .Data (.Err e)].foldlM (Start.apply true) (bare l) = ok l' ∧
      look l'.args.section_start.val ".text" = some 0x2000#u64 ∧ l'.check_short_section_starts = ok (.Err e,l'') := by
  have few : ".text".toByteArray.size = 5 := by decide +kernel
  obtain ⟨l',l'',run,places,check⟩ := addresses true
    [Start.short .Text (.Ok 0x2000#u64),.named ".text" 0x1000#u64,.short .Data (.Err e)] (bare l) ⟨rfl,rfl,rfl⟩
    (by
      intro sect a mem
      have mem : sect = ".text" ∧ a = 0x1000#u64 := by simpa using mem
      rw [mem.1,few]; scalar_tac)
    (by simp; scalar_tac)
  exact ⟨l',l'',run,(places ".text").trans rfl,check.trans rfl⟩

#print axioms addresses
#print axioms refused
#print axioms starts_example
end bald_args_state

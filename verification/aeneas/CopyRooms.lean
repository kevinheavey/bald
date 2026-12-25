import LayoutDyn
import MapLooks
import AllPaths
import ParseLoops
import Straight
/-! Copies of library variables: all names of one address in a library share one copy, which has room for the largest object there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies MapLooks AllPaths
open core.iter.adapters.enumerate core.slice.iter ParseRun
set_option linter.unusedSimpArgs false
namespace CopyRooms
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- What decides the room of a copy: the address in the library, unless the copy shares its room with no name. -/
abbrev Address := bald_input_types.DsoId × Std.U64 × Option Std.Usize

def address (i : Std.Usize) (o : Source) : Address := (o.dso,o.value,if o.alone then some i else none)

theorem address_eq (a b : Address) : (TupleVUT.Insts.CoreCmpEq bald_input_types.DsoId.Insts.CoreCmpEq core.cmp.EqU64 (core.option.Option.Insts.CoreCmpEq core.cmp.EqUsize)).partialEqInst.eq a b =
    ok (decide (a = b)) := by
  obtain ⟨a,s,x⟩ := a
  obtain ⟨b,r,y⟩ := b
  show core.tuple.PartialEqTriple.eq .. = _
  by_cases f : a = b <;> by_cases g : s = r <;> cases x <;> cases y <;>
    simp [core.tuple.PartialEqTriple.eq,core.tuple.PartialEqPair.eq,core.option.PartialEqOption.eq,bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId.eq,f,g]

/-- The rooms after some copies, whose objects in the libraries are `l`. -/
structure Rooms (l : List Source) (slots : List Slot) (of : List Std.Usize) : Prop where
  size : of.length = l.length
  /-- Each copy has a room that is large enough. -/
  fits : ∀ (i : Nat) (o : Source), l[i]? = some o → ∃ (s : Std.Usize) (r : Slot), of[i]? = some s ∧ slots[s.val]? = some r ∧ o.size.val ≤ r.size.val
  /-- Copies share a room exactly if they are at one address. -/
  one : ∀ (i j : Std.Usize) (a b : Source), l[i.val]? = some a → l[j.val]? = some b → (of[i.val]? = of[j.val]? ↔ address i a = address j b)
  /-- A room belongs to its first copy, and the object that the loader copies fills it. -/
  led : ∀ (s : Nat) (r : Slot), slots[s]? = some r → ∃ t : Std.Usize, t.val = s ∧ of[r.lead.val]? = some t ∧ (∀ i : Nat, of[i]? = some t → r.lead.val ≤ i) ∧
    (∃ o : Source, l[r.lead.val]? = some o ∧ r.alignment = o.alignment ∧ r.readonly = o.readonly ∧ r.zero_initialized = o.zero_initialized) ∧
    ∃ (k : Std.Usize) (o : Source), r.largest = .Copy k ∧ l[k.val]? = some o ∧ of[k.val]? = some t ∧ o.size = r.size

/-- The table of the addresses. -/
def Filed (l : List Source) (of : List Std.Usize) (m : std.collections.hash.map.HashMap Address Std.Usize) : Prop :=
  ∀ k s, look m k = some s ↔ ∃ (i : Std.Usize) (o : Source), l[i.val]? = some o ∧ address i o = k ∧ of[i.val]? = some s

theorem Rooms.nothing : Rooms [] [] [] := ⟨rfl,by simp,by simp,by simp⟩

private theorem at_end {T : Type} (l : List T) (x y : T) (i : Nat) : (l++[x])[i]? = some y ↔ l[i]? = some y ∨ i = l.length ∧ y = x := by
  rcases Nat.lt_trichotomy i l.length with c | c | c
  · rw [List.getElem?_append_left c]; simp [Nat.ne_of_lt c]
  · subst c; simp [eq_comm]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]; simp [Nat.ne_of_gt c]

private theorem at_set {T : Type} (l : List T) (x y : T) (i j : Nat) (inside : i < l.length) : (l.set i x)[j]? = some y ↔ i = j ∧ y = x ∨ i ≠ j ∧ l[j]? = some y := by
  rw [List.getElem?_set]
  by_cases c : i = j <;> simp [c,eq_comm]
  intro _; exact c ▸ inside

/-- Two copies of `l` have one room exactly if they are at one address, also if one of them is new. -/
private theorem Rooms.at_one {l slots of m} (h : Rooms l slots of) (f : Filed l of m) {j : Std.Usize} {b : Source} (there : l[j.val]? = some b) (k : Address) (s : Std.Usize) (known : look m k = some s) :
    of[j.val]? = some s ↔ address j b = k := by
  constructor
  · intro x
    obtain ⟨i,a,y,z,w⟩ := (f k s).1 known
    rw [← z]
    exact (h.one j i b a there y).1 (x.trans w.symm)
  · intro x
    obtain ⟨s',_,y,_⟩ := h.fits j.val b there
    have := (f k s').2 ⟨j,b,there,x,y⟩
    rw [known] at this
    rw [y,Option.some.inj this]

/-- A copy at an address that has a room already. -/
theorem Rooms.join {l slots of m} (h : Rooms l slots of) (f : Filed l of m) (n : Std.Usize) (last : n.val = l.length) (o : Source) {s : Std.Usize} (known : look m (address n o) = some s) :
    ∃ r, slots[s.val]? = some r ∧ Rooms (l++[o]) (slots.set s.val (if r.size.val < o.size.val then {r with largest := .Copy n,size := o.size} else r)) (of++[s]) ∧ Filed (l++[o]) (of++[s]) m := by
  obtain ⟨i0,a0,x0,y0,z0⟩ := (f _ _).1 known
  obtain ⟨s',r,z1,here,_⟩ := h.fits i0.val a0 x0
  obtain rfl : s = s' := Option.some.inj (z0.symm.trans z1)
  have room := (List.getElem?_eq_some_iff.1 here).1
  let r' : Slot := if r.size.val < o.size.val then {r with largest := .Copy n,size := o.size} else r
  have grows : r.size.val ≤ r'.size.val ∧ o.size.val ≤ r'.size.val := by dsimp only [r']; split <;> simp <;> omega
  have size : of.length = l.length := h.size
  refine ⟨r,here,⟨by simp [size],?_,?_,?_⟩,?_⟩
  · intro i a x
    rcases (at_end _ _ _ _).1 x with x | ⟨e,rfl⟩
    · obtain ⟨t,q,y,z,w⟩ := h.fits i a x
      by_cases c : s = t
      · subst c
        obtain rfl : r = q := Option.some.inj (here.symm.trans z)
        exact ⟨s,r',(at_end _ _ _ _).2 (.inl y),(at_set _ _ _ _ _ room).2 (.inl ⟨rfl,rfl⟩),w.trans grows.1⟩
      · exact ⟨t,q,(at_end _ _ _ _).2 (.inl y),(at_set _ _ _ _ _ room).2 (.inr ⟨fun e => c (UScalar.eq_of_val_eq e),z⟩),w⟩
    · exact ⟨s,r',(at_end _ _ _ _).2 (.inr ⟨e.trans size.symm,rfl⟩),(at_set _ _ _ _ _ room).2 (.inl ⟨rfl,rfl⟩),grows.2⟩
  · have final : (of++[s])[n.val]? = some s := (at_end _ _ _ _).2 (.inr ⟨last.trans size.symm,rfl⟩)
    have old {j : Nat} {b} (x : l[j]? = some b) : (of++[s])[j]? = of[j]? := List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 x).1; omega)
    intro i j a b x y
    rcases (at_end _ _ _ _).1 x with x' | ⟨e,rfl⟩ <;> rcases (at_end _ _ _ _).1 y with y' | ⟨e',rfl⟩
    · rw [old x',old y']; exact h.one i j a b x' y'
    · obtain rfl : j = n := UScalar.eq_of_val_eq (e'.trans last.symm)
      rw [old x',final]; exact h.at_one f x' _ s known
    · obtain rfl : i = n := UScalar.eq_of_val_eq (e.trans last.symm)
      rw [old y',final,eq_comm,h.at_one f y' _ s known,eq_comm]
    · obtain rfl : i = j := UScalar.eq_of_val_eq (e.trans e'.symm)
      simp
  · intro t q x
    have more {i : Nat} {u : Std.Usize} (y : (of++[s])[i]? = some u) (least : ∀ i, of[i]? = some u → q.lead.val ≤ i) (inside : q.lead.val < l.length) : q.lead.val ≤ i := by
      rcases (at_end _ _ _ _).1 y with y | ⟨y,_⟩
      · exact least i y
      · omega
    rcases (at_set _ _ _ _ _ room).1 x with ⟨rfl,rfl⟩ | ⟨ne,x⟩
    · obtain ⟨u,e,a,b,⟨o',c,d⟩,k,o2,p1,p2,p3,p4⟩ := h.led s.val r here
      obtain rfl : u = s := UScalar.eq_of_val_eq e
      have lead : r'.lead = r.lead ∧ r'.alignment = r.alignment ∧ r'.readonly = r.readonly ∧ r'.zero_initialized = r.zero_initialized := by dsimp only [r']; split <;> simp
      have inside := (List.getElem?_eq_some_iff.1 c).1
      refine ⟨u,rfl,by rw [lead.1]; exact (at_end _ _ _ _).2 (.inl a),fun i y => more y (fun i z => (congrArg UScalar.val lead.1).le.trans (b i z)) ((congrArg UScalar.val lead.1).trans_lt inside),
        ⟨o',by rw [lead.1]; exact (at_end _ _ _ _).2 (.inl c),lead.2.1.trans d.1,lead.2.2.1.trans d.2.1,lead.2.2.2.trans d.2.2⟩,?_⟩
      by_cases bigger : r.size.val < o.size.val
      · refine ⟨n,o,by simp [r',bigger],(at_end _ _ _ _).2 (.inr ⟨last,rfl⟩),(at_end _ _ _ _).2 (.inr ⟨last.trans size.symm,rfl⟩),by simp [r',bigger]⟩
      · exact ⟨k,o2,by simpa [r',bigger] using p1,(at_end _ _ _ _).2 (.inl p2),(at_end _ _ _ _).2 (.inl p3),by simpa [r',bigger] using p4⟩
    · obtain ⟨u,e,a,b,⟨o',c,d⟩,k,o2,p1,p2,p3,p4⟩ := h.led t q x
      exact ⟨u,e,(at_end _ _ _ _).2 (.inl a),fun i y => more y b (List.getElem?_eq_some_iff.1 c).1,⟨o',(at_end _ _ _ _).2 (.inl c),d⟩,
        k,o2,p1,(at_end _ _ _ _).2 (.inl p2),(at_end _ _ _ _).2 (.inl p3),p4⟩
  · intro k t
    constructor
    · intro x
      obtain ⟨i,a,y,z,w⟩ := (f k t).1 x
      exact ⟨i,a,(at_end _ _ _ _).2 (.inl y),z,(at_end _ _ _ _).2 (.inl w)⟩
    · rintro ⟨i,a,y,z,w⟩
      rcases (at_end _ _ _ _).1 y with y | ⟨e,rfl⟩ <;> rcases (at_end _ _ _ _).1 w with w | ⟨e',rfl⟩
      · exact (f k t).2 ⟨i,a,y,z,w⟩
      · have := (List.getElem?_eq_some_iff.1 y).1; omega
      · have := (List.getElem?_eq_some_iff.1 w).1; omega
      · obtain rfl : i = n := UScalar.eq_of_val_eq (e.trans last.symm)
        rw [← z]; exact known

/-- A copy at a new address. -/
theorem Rooms.open_ {l slots of m} (h : Rooms l slots of) (f : Filed l of m) (n : Std.Usize) (last : n.val = l.length) (o : Source) (new : look m (address n o) = none)
    {s : Std.Usize} (is : s.val = slots.length) :
    Rooms (l++[o]) (slots++[⟨n,.Copy n,o.size,o.alignment,o.readonly,o.zero_initialized⟩]) (of++[s]) ∧ Filed (l++[o]) (of++[s]) ⟨(address n o,s) :: m.entries⟩ := by
  have size : of.length = l.length := h.size
  have fresh {j : Std.Usize} {b} (x : l[j.val]? = some b) : address j b ≠ address n o := by
    intro e
    obtain ⟨t,_,y,_⟩ := h.fits j.val b x
    have := (f _ t).2 ⟨j,b,x,e,y⟩
    rw [new] at this; cases this
  have small {i : Nat} {t : Std.Usize} (x : of[i]? = some t) : t.val < slots.length := by
    have := (List.getElem?_eq_some_iff.1 x).1
    obtain ⟨t',r,y,z,_⟩ := h.fits i _ (List.getElem?_eq_getElem (by omega))
    obtain rfl : t = t' := Option.some.inj (x.symm.trans y)
    exact (List.getElem?_eq_some_iff.1 z).1
  have final : (of++[s])[n.val]? = some s := (at_end _ _ _ _).2 (.inr ⟨last.trans size.symm,rfl⟩)
  have old {j : Nat} {b} (x : l[j]? = some b) : (of++[s])[j]? = of[j]? := List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 x).1; omega)
  have other {j : Std.Usize} {b} (x : l[j.val]? = some b) : of[j.val]? ≠ some s := fun y => by have := small y; omega
  refine ⟨⟨by simp [size],?_,?_,?_⟩,?_⟩
  · intro i a x
    rcases (at_end _ _ _ _).1 x with x | ⟨e,rfl⟩
    · obtain ⟨t,q,y,z,w⟩ := h.fits i a x
      exact ⟨t,q,(at_end _ _ _ _).2 (.inl y),(at_end _ _ _ _).2 (.inl z),w⟩
    · exact ⟨s,_,(at_end _ _ _ _).2 (.inr ⟨e.trans size.symm,rfl⟩),(at_end _ _ _ _).2 (.inr ⟨is,rfl⟩),Nat.le_refl _⟩
  · intro i j a b x y
    rcases (at_end _ _ _ _).1 x with x' | ⟨e,rfl⟩ <;> rcases (at_end _ _ _ _).1 y with y' | ⟨e',rfl⟩
    · rw [old x',old y']; exact h.one i j a b x' y'
    · obtain rfl : j = n := UScalar.eq_of_val_eq (e'.trans last.symm)
      rw [old x',final]; exact iff_of_false (other x') (fresh x')
    · obtain rfl : i = n := UScalar.eq_of_val_eq (e.trans last.symm)
      rw [old y',final]; exact iff_of_false (fun z => other y' z.symm) (fun z => fresh y' z.symm)
    · obtain rfl : i = j := UScalar.eq_of_val_eq (e.trans e'.symm)
      simp
  · intro t q x
    rcases (at_end _ _ _ _).1 x with x | ⟨e,rfl⟩
    · obtain ⟨u,e,a,b,⟨o',c,d⟩,k,o2,p1,p2,p3,p4⟩ := h.led t q x
      refine ⟨u,e,(at_end _ _ _ _).2 (.inl a),fun i y => ?_,⟨o',(at_end _ _ _ _).2 (.inl c),d⟩,k,o2,p1,(at_end _ _ _ _).2 (.inl p2),(at_end _ _ _ _).2 (.inl p3),p4⟩
      rcases (at_end _ _ _ _).1 y with y | ⟨y,_⟩
      · exact b i y
      · have := (List.getElem?_eq_some_iff.1 c).1; omega
    · refine ⟨s,is.trans e.symm,final,fun i y => ?_,⟨o,(at_end _ _ _ _).2 (.inr ⟨last,rfl⟩),rfl,rfl,rfl⟩,n,o,rfl,(at_end _ _ _ _).2 (.inr ⟨last,rfl⟩),final,rfl⟩
      rcases (at_end _ _ _ _).1 y with y | ⟨y,_⟩
      · have := small y; omega
      · show n.val ≤ i; omega
  · intro k t
    rw [look_push]
    by_cases e : k = address n o
    · subst e
      rw [ite_eq_left rfl]
      constructor
      · rintro ⟨⟩
        exact ⟨n,o,(at_end _ _ _ _).2 (.inr ⟨last,rfl⟩),rfl,final⟩
      · rintro ⟨i,a,y,z,w⟩
        rcases (at_end _ _ _ _).1 y with y | ⟨e,rfl⟩
        · exact absurd z (fresh y)
        · rcases (at_end _ _ _ _).1 w with w | ⟨_,rfl⟩
          · have := (List.getElem?_eq_some_iff.1 w).1; omega
          · rfl
    · rw [ite_eq_right e]
      constructor
      · intro x
        obtain ⟨i,a,y,z,w⟩ := (f k t).1 x
        exact ⟨i,a,(at_end _ _ _ _).2 (.inl y),z,(at_end _ _ _ _).2 (.inl w)⟩
      · rintro ⟨i,a,y,z,w⟩
        rcases (at_end _ _ _ _).1 y with y | ⟨e',rfl⟩
        · rw [old y] at w
          exact (f k t).2 ⟨i,a,y,z,w⟩
        · obtain rfl : i = n := UScalar.eq_of_val_eq (e'.trans last.symm)
          exact absurd z.symm e

/-- There are no more rooms than copies. -/
theorem Rooms.few {l slots of} (h : Rooms l slots of) : slots.length ≤ of.length := by
  have sub : List.range slots.length ⊆ of.map (·.val) := by
    intro s mem
    obtain ⟨t,e,a,_⟩ := h.led s _ (List.getElem?_eq_getElem (List.mem_range.1 mem))
    exact List.mem_map.2 ⟨t,List.mem_of_getElem? a,e⟩
  simpa using (List.nodup_range.subperm sub).length_le

/-- What the copies stand for in their libraries. -/
def Objects (sources : Sources) (copies : List bald_layout_types.CopyRelocation) (l : List Source) : Prop :=
  ∀ (i : Nat) o, l[i]? = some o → ∃ c, copies[i]? = some c ∧ copied_object c.global sources = ok (.Ok o)

/-- What the loop writes into a copy. -/
def noted (c : bald_layout_types.CopyRelocation) (o : Source) : bald_layout_types.CopyRelocation := {c with readonly := o.readonly,weak := o.weak}

private theorem next_copy {T : Type} {it it' : Enumerate (IterMut T)} {o restore}
    (h : IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut T) it = ok (o,it',restore)) :
    (o = none ∧ it.iter.slice.val.length ≤ it.iter.i ∧ it'.iter = it.iter ∧ ∀ e, restore e none = e) ∨
      ∃ x, o = some (it.count,x) ∧ it.iter.slice.val[it.iter.i]? = some x ∧ it'.iter.slice = it.iter.slice ∧
        it'.iter.i = it.iter.i + 1 ∧ it'.count.val = it.count.val + 1 ∧
        ∀ e m y, (restore e (some (m,y))).iter.slice.val = e.iter.slice.val.set it.iter.i y := by
  simp only [IteratorEnumerate.next_mut,IteratorIterMut.next] at h
  by_cases lt : it.iter.i < it.iter.slice.val.length
  · simp only [show it.iter.i < it.iter.slice.len.val from lt,↓reduceDIte] at h
    peel h with r first
    cases ParseRun.same first
    peel h with n total
    cases ParseRun.same h
    exact .inr ⟨_,rfl,List.getElem?_eq_getElem lt,rfl,rfl,by dsimp only; rw [ParseRun.plus total]; rfl,fun e m y => by simp [Slice.setAtNat]⟩
  · simp only [show ¬it.iter.i < it.iter.slice.len.val from lt,↓reduceDIte] at h
    peel h with r first
    cases ParseRun.same first
    cases ParseRun.same h
    exact .inl ⟨rfl,by omega,rfl,fun e => by simp⟩

private theorem fit_exact (r : Slot) (n : Std.U64) (w : Largest) : Slot.fit r n w = ok (if r.size.val < n.val then {r with largest := w,size := n} else r) := by
  unfold Slot.fit
  by_cases h : r.size.val < n.val <;> simp [h]

private theorem slot_written (v : alloc.vec.Vec Slot) (i : Std.Usize) (r : Slot) (there : v.val[i.val]? = some r) :
    ∃ put, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Slot) v i = ok (r,put) ∧ ∀ k, (put k).val = v.val.set i.val k := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.1 there
  obtain ⟨⟨x,put⟩,write,at_,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice i inside)
  obtain rfl : x = r := at_.trans is
  refine ⟨fun k => ⟨v.slice.set i k⟩,?_,fun k => ?_⟩
  · simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,write]
    erw [bind_tc_ok]
    rfl
  · exact Slice.set_val_eq ..

private structure Inv (sources : Sources) (copies : List bald_layout_types.CopyRelocation) (x : Enumerate (IterMut bald_layout_types.CopyRelocation) ×
    (Enumerate (IterMut bald_layout_types.CopyRelocation) → Enumerate (IterMut bald_layout_types.CopyRelocation)) × std.collections.hash.map.HashMap Address Std.Usize ×
    alloc.vec.Vec Std.Usize × alloc.vec.Vec Slot) (l : List Source) : Prop where
  over : x.1.iter.slice.val = copies
  at_ : x.1.iter.i = l.length
  count : x.1.count.val = l.length
  inside : l.length ≤ copies.length
  objects : Objects sources copies l
  rooms : Rooms l x.2.2.2.2.val x.2.2.2.1.val
  filed : Filed l x.2.2.2.1.val x.2.2.1
  writes : ∀ e : Enumerate (IterMut bald_layout_types.CopyRelocation), e.iter.slice.val.length = copies.length →
    (x.2.1 e).iter.slice.val = List.zipWith noted copies l ++ e.iter.slice.val.drop l.length

private theorem round (sources : Sources) (copies : List bald_layout_types.CopyRelocation) (x) (l : List Source) (h : Inv sources copies x l) :
    Every (assign_loop.body sources sources.lld x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun r => match r with
      | .cont y => ∃ o, Inv sources copies y (l++[o])
      | .done (.Ok (slots,of),e) => l.length = copies.length ∧ Rooms l slots.val of.val ∧ Objects sources copies l ∧ e.iter.slice.val = List.zipWith noted copies l
      | .done (.Err _,_) => True := by
  obtain ⟨it,back,map,of,slots⟩ := x
  obtain ⟨over,at_,count,inside,objects,rooms,filed,writes⟩ := h
  dsimp only at over at_ count inside objects rooms filed writes ⊢
  unfold assign_loop.body
  refine Every.step fun p hp => ?_
  obtain ⟨o,it',restore⟩ := p
  dsimp only [uncurry]
  rcases next_copy hp with ⟨rfl,past,same,none_⟩ | ⟨c,rfl,here,slice_,next,count',put⟩
  · refine Every.value ?_
    have full : l.length = copies.length := by rw [over] at past; omega
    refine ⟨full,rooms,objects,?_⟩
    rw [none_,writes _ (by rw [same,over]),same,over,full,List.drop_length,List.append_nil]
  · rw [over,at_] at here
    have inside' : l.length < copies.length := (List.getElem?_eq_some_iff.1 here).1
    refine Every.step fun r hr => ?_
    cases r with
    | Err e =>
      refine Every.known (x := .Break (.Err e)) (by simp [core.result.Result.Insts.CoreOpsTry.branch]) ?_
      dsimp only
      refine Every.step fun r' hr' => Every.value ?_
      have : r' = .Err e := by
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] using hr'.symm
      subst this; trivial
    | Ok o =>
      refine Every.known (x := .Continue o) (by simp [core.result.Result.Insts.CoreOpsTry.branch]) ?_
      dsimp only
      have alone_ : (if o.alone = true then ok (some it.count,fun cr e => restore e (some (it.count,cr))) else ok (none,fun cr e => restore e (some (it.count,cr)))) =
          ok (if o.alone = true then some it.count else none,fun (cr : bald_layout_types.CopyRelocation) (e : Enumerate (IterMut bald_layout_types.CopyRelocation)) => restore e (some (it.count,cr))) := by
        split <;> rfl
      refine Every.known alone_ ?_
      have objects' : Objects sources copies (l++[o]) := by
        intro i a x
        rcases (at_end _ _ _ _).1 x with x | ⟨rfl,rfl⟩
        · exact objects i a x
        · exact ⟨c,here,hr⟩
      have writes' (e : Enumerate (IterMut bald_layout_types.CopyRelocation)) (size : e.iter.slice.val.length = copies.length) :
          (back (restore e (some (it.count,noted c o)))).iter.slice.val = List.zipWith noted copies (l++[o]) ++ e.iter.slice.val.drop (l++[o]).length := by
        have more : List.zipWith noted copies (l++[o]) = List.zipWith noted copies l ++ [noted c o] := by
          apply List.ext_getElem?
          intro i
          have short : (List.zipWith noted copies l).length = l.length := by simp; omega
          rcases Nat.lt_trichotomy i l.length with x | rfl | x
          · rw [List.getElem?_append_left (by omega),List.getElem?_zipWith,List.getElem?_zipWith,List.getElem?_append_left x]
          · rw [List.getElem?_append_right (by omega),List.getElem?_zipWith,here,List.getElem?_append_right (by omega)]
            simp [short]
          · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
        rw [writes _ (by rw [put]; simpa using size),put,at_,more,List.append_assoc]
        congr 1
        rw [List.drop_eq_getElem_cons (by simp; omega),List.drop_set_of_lt (by omega)]
        simp
      have go (map' : std.collections.hash.map.HashMap Address Std.Usize) (of' : alloc.vec.Vec Std.Usize) (slots' : alloc.vec.Vec Slot) (rooms' : Rooms (l++[o]) slots'.val of'.val)
          (filed' : Filed (l++[o]) of'.val map') : Inv sources copies (it',fun e => back (restore e (some (it.count,noted c o))),map',of',slots') (l++[o]) :=
        ⟨by dsimp only; rw [slice_]; exact over,by dsimp only; rw [next,at_]; simp,by dsimp only; rw [count',count]; simp,by simp; omega,objects',rooms',filed',writes'⟩
      simp only [uncurry]
      have length : of.val.length = l.length := rooms.size
      have last : it.count.val = l.length := count
      have wide : l.length < Std.Usize.max := by have := it'.count.hmax; scalar_tac
      rcases entered _ map (address it.count o) (address_eq _) with ⟨n,j,s,known,entry,run⟩ | ⟨new,run⟩
      · obtain ⟨r,there,rooms',filed'⟩ := rooms.join filed it.count last o known
        obtain ⟨of',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec of s (by omega))
        obtain ⟨put',write,wrote⟩ := slot_written slots s r there
        refine Every.known run ?_
        simp only [uncurry,std.collections.hash.map.OccupiedEntry.get,entry,Std.bind_ok,bind_tc_ok,push,write,fit_exact,std.collections.hash.map.Entry.entries]
        refine Every.value (show ∃ o, Inv sources copies _ (l++[o]) from ⟨o,go _ of' (put' _) ?_ ?_⟩)
        · rw [is,wrote]; exact rooms'
        · rw [is]; exact filed'
      · have few : slots.val.length ≤ of.val.length := rooms.few
        obtain ⟨slots',added,are⟩ := Straight.result (alloc.vec.Vec.push_spec slots ⟨it.count,.Copy it.count,o.size,o.alignment,o.readonly,o.zero_initialized⟩ (by omega))
        have is_ : (alloc.vec.Vec.len slots).val = slots.val.length := by simp
        obtain ⟨rooms',filed'⟩ := rooms.open_ filed it.count last o new is_
        obtain ⟨of',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec of (alloc.vec.Vec.len slots) (by omega))
        obtain ⟨put',write,wrote⟩ := slot_written slots' (alloc.vec.Vec.len slots) ⟨it.count,.Copy it.count,o.size,o.alignment,o.readonly,o.zero_initialized⟩ (by rw [are,is_]; simp)
        refine Every.known run ?_
        simp only [uncurry,std.collections.hash.map.VacantEntry.insert,added,Std.bind_ok,bind_tc_ok,push,write,fit_exact,std.collections.hash.map.Entry.entries,Nat.lt_irrefl,ite_false]
        refine Every.value (show ∃ o, Inv sources copies _ (l++[o]) from ⟨o,go _ of' (put' _) ?_ ?_⟩)
        · rw [is,wrote,are,is_]; simpa using rooms'
        · rw [is]; exact filed'

/-- `assign` gives the copies their rooms, and notes whether the object of each is weak and read-only. -/
theorem assigned (copies : Slice bald_layout_types.CopyRelocation) (sources : Sources) :
    Every (assign copies sources) fun r => match r with
      | (.Ok (slots,of),after) => ∃ l, l.length = copies.val.length ∧ Objects sources copies.val l ∧ Rooms l slots.val of.val ∧ after.val = List.zipWith noted copies.val l
      | (.Err _,_) => True := by
  unfold assign
  refine Every.step fun map hm => Every.step fun p hp => ?_
  obtain ⟨im,iter_back⟩ := p
  refine Every.step fun p hq => ?_
  obtain ⟨it,default_back⟩ := p
  refine Every.step fun p run => ?_
  obtain ⟨r,e⟩ := p
  refine Every.value ?_
  cases ParseRun.same hm
  cases ParseRun.same hp
  cases ParseRun.same hq
  unfold assign_loop at run
  have done_ := loop_ok (fun x => ∃ l, Inv sources copies.val x l) (fun x => copies.val.length - x.1.iter.i)
    (fun r => match r with
      | (.Ok (slots,of),e) => ∃ l, l.length = copies.val.length ∧ Rooms l slots.val of.val ∧ Objects sources copies.val l ∧ e.iter.slice.val = List.zipWith noted copies.val l
      | (.Err _,_) => True)
    (by
      rintro ⟨it,back,map,of,slots⟩ ⟨it',back',map',of',slots'⟩ ⟨l,inv⟩ go
      obtain ⟨o,next⟩ := round sources copies.val _ l inv _ go
      refine ⟨⟨_,next⟩,?_⟩
      have a := inv.at_
      have b := next.at_
      have c := next.inside
      simp only [List.length_append,List.length_singleton] at b c
      dsimp only at a b ⊢
      omega)
    (by
      rintro ⟨it,back,map,of,slots⟩ ⟨z,e⟩ ⟨l,inv⟩ go
      have := round sources copies.val _ l inv _ go
      cases z with
      | Err => trivial
      | Ok z => exact ⟨l,this⟩)
    (⟨⟨copies,0⟩,0#usize⟩,fun e => e,⟨[]⟩,alloc.vec.Vec.with_capacity Std.Usize copies.len,alloc.vec.Vec.new Slot) _
    ⟨[],⟨rfl,rfl,rfl,Nat.zero_le _,fun i o x => by simp at x,by simpa [alloc.vec.Vec.with_capacity] using Rooms.nothing,fun k s => by simp [look],fun e _ => by simp⟩⟩ run
  cases r with
  | Err => trivial
  | Ok z =>
    obtain ⟨l,a,b,c,d⟩ := done_
    exact ⟨l,a,c,b,d⟩

/-- A room after some of the aliases, which can only have made it larger. -/
structure Grown (aliases : List bald_layout_types.CopyAlias) (of : List Std.Usize) (k : Nat) (s : Nat) (r r' : Slot) : Prop where
  lead : r'.lead = r.lead
  alignment : r'.alignment = r.alignment
  readonly : r'.readonly = r.readonly
  zero : r'.zero_initialized = r.zero_initialized
  larger : r.size.val ≤ r'.size.val
  /-- The object that the loader copies fills the room. -/
  whole : r' = r ∨ ∃ (i : Std.Usize) (a : bald_layout_types.CopyAlias), r'.largest = .Alias i ∧ aliases[i.val]? = some a ∧ a.size = r'.size ∧ a.copy.val = r.lead.val
  /-- Each of these aliases has room. -/
  fits : ∀ (i : Nat) (a : bald_layout_types.CopyAlias), i < k → aliases[i]? = some a → a.copy.val = r.lead.val → (∃ t : Std.Usize, t.val = s ∧ of[a.copy.val]? = some t) → a.size.val ≤ r'.size.val

private theorem read {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · cases ParseRun.same h; assumption

private theorem Grown.next {aliases of k s r r'} (h : Grown aliases of k s r r') {a : bald_layout_types.CopyAlias} (at_ : aliases[k]? = some a)
    (ok_ : a.copy.val = r.lead.val → (∃ t : Std.Usize, t.val = s ∧ of[a.copy.val]? = some t) → a.size.val ≤ r'.size.val) : Grown aliases of (k+1) s r r' := by
  refine {h with fits := fun i b less x y z => ?_}
  rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
  · exact h.fits i b less x y z
  · obtain rfl : a = b := Option.some.inj (at_.symm.trans x)
    exact ok_ y z

private abbrev Some_ (aliases : Slice bald_layout_types.CopyAlias) (of : Slice Std.Usize) (slots : Slice Slot) (k : Nat)
    (x : Enumerate (core.slice.iter.Iter bald_layout_types.CopyAlias) × Slice Slot) : Prop :=
  Before aliases k x.1 ∧ x.2.val.length = slots.val.length ∧ ∀ s r, slots.val[s]? = some r → ∃ r', x.2.val[s]? = some r' ∧ Grown aliases.val of.val k s r r'

private theorem alias_round (aliases : Slice bald_layout_types.CopyAlias) (of : Slice Std.Usize) (slots : Slice Slot) (x) (k : Nat) (h : Some_ aliases of slots k x) :
    Every (share_with_aliases_loop.body of x.1 x.2) fun r => match r with
      | .cont y => k < aliases.val.length ∧ Some_ aliases of slots (k+1) y
      | .done after => after.val.length = slots.val.length ∧ ∀ s r, slots.val[s]? = some r → ∃ r', after.val[s]? = some r' ∧ Grown aliases.val of.val aliases.val.length s r r' := by
  obtain ⟨it,now⟩ := x
  obtain ⟨before,size,grown⟩ := h
  dsimp only at before size grown ⊢
  unfold share_with_aliases_loop.body
  refine Every.step fun p hp => ?_
  obtain ⟨o,it'⟩ := p
  dsimp only [uncurry]
  rcases next_ok before hp with ⟨rfl,past⟩ | ⟨i,a,rfl,iv,here,before'⟩
  · refine Every.value ⟨size,fun s r x => ?_⟩
    obtain ⟨r',y,g⟩ := grown s r x
    exact ⟨r',y,{g with fits := fun i b less x => g.fits i b (by omega) x}⟩
  have inside := (List.getElem?_eq_some_iff.1 here).1
  refine Every.known (x := (UScalar.cast .Usize a.copy : Std.Usize)) rfl ?_
  have value : (UScalar.cast .Usize a.copy : Std.Usize).val = a.copy.val := by simp
  refine Every.step fun o1 h1 => ?_
  have got_ : o1 = of.val[a.copy.val]? := by
    rw [← value]; simpa [core.slice.Slice.get,core.slice.index.Usize.get] using h1.symm
  cases o1 with
  | none =>
    refine Every.value ⟨inside,before',size,fun s r x => ?_⟩
    obtain ⟨r',y,g⟩ := grown s r x
    exact ⟨r',y,g.next here fun _ ⟨t,_,z⟩ => by rw [← got_] at z; cases z⟩
  | some t =>
    dsimp only
    refine Every.step fun q hq => ?_
    have there := read hq
    have room := (List.getElem?_eq_some_iff.1 there).1
    refine Every.either (fun leads => ?_) fun other => ?_
    · obtain ⟨⟨q',put⟩,write,is,rfl⟩ := Straight.result (Slice.index_mut_usize_spec now t room)
      obtain rfl : q' = q := by
        have := List.getElem?_eq_getElem room
        rw [there] at this
        exact is.trans (Option.some.inj this).symm
      simp only [write,fit_exact,Std.bind_ok,bind_tc_ok,uncurry]
      refine Every.value ⟨inside,before',by simpa using size,fun s r x => ?_⟩
      obtain ⟨r',y,g⟩ := grown s r x
      have first : a.copy.val = q'.lead.val := by rw [← value,leads]
      simp only [Slice.set_val_eq]
      by_cases e : t.val = s
      · subst e
        obtain rfl : q' = r' := Option.some.inj (there.symm.trans y)
        refine ⟨_,(at_set _ _ _ _ _ room).2 (.inl ⟨rfl,rfl⟩),?_⟩
        by_cases bigger : q'.size.val < a.size.val
        · simp only [bigger,ite_true]
          exact {
            lead := g.lead, alignment := g.alignment, readonly := g.readonly, zero := g.zero
            larger := g.larger.trans (Nat.le_of_lt bigger)
            whole := .inr ⟨i,a,rfl,by rw [iv]; exact here,rfl,by rw [first,g.lead]⟩
            fits := fun j b less x y z => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
              · exact (g.fits j b less x y z).trans (Nat.le_of_lt bigger)
              · obtain rfl : a = b := Option.some.inj (here.symm.trans x)
                exact Nat.le_refl _ }
        · simp only [bigger,ite_false]
          exact g.next here fun _ _ => Nat.le_of_not_lt bigger
      · refine ⟨r',(at_set _ _ _ _ _ room).2 (.inr ⟨e,y⟩),g.next here fun _ ⟨t',e',z⟩ => absurd ?_ e⟩
        rw [← e',Option.some.inj (got_.trans z)]
    · refine Every.value ⟨inside,before',size,fun s r x => ?_⟩
      obtain ⟨r',y,g⟩ := grown s r x
      refine ⟨r',y,g.next here fun l ⟨t',e,z⟩ => absurd ?_ other⟩
      obtain rfl : t = t' := Option.some.inj (got_.trans z)
      rw [← e,there] at y
      obtain rfl := Option.some.inj y
      exact UScalar.eq_of_val_eq (by rw [g.lead,value]; exact l.symm)

/-- `share_with_aliases` makes the room of a copy large enough for the other names of its address. -/
theorem aliased (aliases : Slice bald_layout_types.CopyAlias) (of : Slice Std.Usize) (slots : Slice Slot) :
    Every (share_with_aliases aliases of slots) fun after => after.val.length = slots.val.length ∧
      ∀ s r, slots.val[s]? = some r → ∃ r', after.val[s]? = some r' ∧ Grown aliases.val of.val aliases.val.length s r r' := by
  unfold share_with_aliases
  refine Every.step fun i hi => Every.step fun it hit => fun after run => ?_
  cases ParseRun.same hi
  cases ParseRun.same hit
  unfold share_with_aliases_loop at run
  exact loop_ok (fun x => ∃ k, k ≤ aliases.val.length ∧ Some_ aliases of slots k x) (fun x => aliases.val.length - x.1.count.val)
    (fun after => after.val.length = slots.val.length ∧ ∀ s r, slots.val[s]? = some r → ∃ r', after.val[s]? = some r' ∧ Grown aliases.val of.val aliases.val.length s r r')
    (by
      rintro ⟨it,now⟩ ⟨it',now'⟩ ⟨k,_,h⟩ go
      obtain ⟨less,h'⟩ := alias_round aliases of slots _ k h _ go
      refine ⟨⟨k+1,less,h'⟩,?_⟩
      have a := h.1.2
      have b := h'.1.2
      dsimp only at a b ⊢
      omega)
    (by
      rintro ⟨it,now⟩ z ⟨k,_,h⟩ go
      exact alias_round aliases of slots _ k h _ go)
    (⟨⟨aliases,0⟩,0#usize⟩,slots) _
    ⟨0,Nat.zero_le _,⟨rfl,rfl⟩,rfl,fun s r x => ⟨r,x,⟨rfl,rfl,rfl,rfl,Nat.le_refl _,.inl rfl,fun i a less => absurd less (Nat.not_lt_zero _)⟩⟩⟩ run

/-- Whether the loader copies the object of copy `i` into the room. -/
def Copied (r : Slot) (i : Nat) : Prop := r.zero_initialized = false ∧ r.size ≠ 0#u64 ∧ ∃ k : Std.Usize, k.val = i ∧ r.largest = .Copy k

theorem copied_by_exact (r : Slot) (i : Std.Usize) : ∃ b, Slot.copied_by r i = ok b ∧ (b = true ↔ Copied r i.val) := by
  unfold Slot.copied_by Copied
  cases z : r.zero_initialized
  · by_cases s : r.size = 0#u64
    · exact ⟨false,by simp [s],by simp [s]⟩
    · cases l : r.largest with
      | Copy k =>
        refine ⟨decide (k = i),by simp [s,Largest.Insts.CoreCmpPartialEqLargest.eq,Discriminant.read_discriminant,Largest.read_discriminant,core.cmp.impls.PartialEqUsize.eq,lift],?_⟩
        rw [decide_eq_true_iff]
        constructor
        · rintro rfl; exact ⟨rfl,s,k,rfl,rfl⟩
        · rintro ⟨_,_,k',x,y⟩
          cases y; exact UScalar.eq_of_val_eq x
      | Alias k =>
        refine ⟨false,by simp [s,Largest.Insts.CoreCmpPartialEqLargest.eq,Discriminant.read_discriminant,Largest.read_discriminant],by simp⟩
  · exact ⟨false,by simp,by simp⟩

/-- A copy after `finish`: it has the address of its room, and a record unless the record of the room names another object. -/
structure Finished (slots : List Slot) (of : List Std.Usize) (addresses : List Std.U64) (i : Nat) (c after : bald_layout_types.CopyRelocation) : Prop where
  global : after.global = c.global
  readonly : after.readonly = c.readonly
  room : ∃ (s : Std.Usize) (r : Slot), of[i]? = some s ∧ slots[s.val]? = some r ∧ addresses[s.val]? = some after.address ∧ (after.duplicate = false ↔ Copied r i)

/-- The loop before copy `n`: whatever the later copies become, the earlier ones are told. -/
private structure Telling (slots : List Slot) (of : List Std.Usize) (addresses : List Std.U64) (copies : List bald_layout_types.CopyRelocation) (n : Nat)
    (x : Enumerate (IterMut bald_layout_types.CopyRelocation) × (Enumerate (IterMut bald_layout_types.CopyRelocation) → Enumerate (IterMut bald_layout_types.CopyRelocation))) : Prop where
  over : x.1.iter.slice.val = copies
  at_ : x.1.iter.i = n
  count : x.1.count.val = n
  inside : n ≤ copies.length
  writes : ∀ e : Enumerate (IterMut bald_layout_types.CopyRelocation), e.iter.slice.val.length = copies.length → (x.2 e).iter.slice.val.length = copies.length ∧
    (∀ i, n ≤ i → (x.2 e).iter.slice.val[i]? = e.iter.slice.val[i]?) ∧
    ∀ i c, i < n → copies[i]? = some c → ∃ c', (x.2 e).iter.slice.val[i]? = some c' ∧ Finished slots of addresses i c c'

private theorem tell (copies : List bald_layout_types.CopyRelocation) (slots : Slice Slot) (of : Slice Std.Usize) (addresses : Slice Std.U64) (globals : Slice bald_resolve_types.Global) (lld : Bool)
    (x) (n : Nat) (h : Telling slots.val of.val addresses.val copies n x) : Every (finish_loop.body globals lld slots of addresses x.1 x.2) fun r => match r with
      | .cont y => n < copies.length ∧ Telling slots.val of.val addresses.val copies (n+1) y
      | .done e => n = copies.length ∧ e.iter.slice.val.length = copies.length ∧ ∀ i c, copies[i]? = some c → ∃ c', e.iter.slice.val[i]? = some c' ∧ Finished slots.val of.val addresses.val i c c' := by
  obtain ⟨it,back⟩ := x
  obtain ⟨over,at_,count,inside,writes⟩ := h
  dsimp only at over at_ count inside writes ⊢
  unfold finish_loop.body
  refine Every.step fun p hp => ?_
  obtain ⟨o,it',restore⟩ := p
  dsimp only [uncurry]
  rcases next_copy hp with ⟨rfl,past,same,none_⟩ | ⟨c,rfl,here,slice_,next,count',put⟩
  · refine Every.value ?_
    have full : n = copies.length := by rw [over] at past; omega
    obtain ⟨a,b,d⟩ := writes it' (by rw [same,over])
    rw [none_]
    exact ⟨full,a,fun i c x => d i c (by have := (List.getElem?_eq_some_iff.1 x).1; omega) x⟩
  · rw [over,at_] at here
    have less : n < copies.length := (List.getElem?_eq_some_iff.1 here).1
    refine Every.step fun s hs => Every.step fun a ha => Every.step fun r hr => ?_
    obtain ⟨b,cb,cb'⟩ := copied_by_exact r it.count
    refine Every.known cb ?_
    have go (c' : bald_layout_types.CopyRelocation) (g : c'.global = c.global) (ro : c'.readonly = c.readonly) (ad : c'.address = a) (du : c'.duplicate = decide ¬b = true) :
        Telling slots.val of.val addresses.val copies (n+1) (it',fun e => back (restore e (some (it.count,c')))) := by
      have told : Finished slots.val of.val addresses.val n c c' :=
        ⟨g,ro,s,r,by rw [← count]; exact read hs,read hr,by rw [ad]; exact read ha,by rw [du,← count,← cb']; simp⟩
      refine ⟨by dsimp only; rw [slice_]; exact over,by dsimp only; rw [next,at_],by dsimp only; rw [count',count],less,fun e size => ?_⟩
      obtain ⟨x,y,z⟩ := writes (restore e (some (it.count,c'))) (by rw [put]; simpa using size)
      dsimp only
      refine ⟨x,fun i low => ?_,fun i d low is => ?_⟩
      · rw [y i (by omega),put,at_,List.getElem?_set_ne (by omega)]
      · by_cases last : i < n
        · exact z i d last is
        · obtain rfl : i = n := by omega
          obtain rfl : c = d := Option.some.inj (here.symm.trans is)
          exact ⟨c',by rw [y i (Nat.le_refl _),put,at_,List.getElem?_set_self (by omega)],told⟩
    refine Every.either (fun _ => Every.either (fun _ => Every.value ⟨less,go _ rfl rfl rfl rfl⟩) fun _ => ?_) fun _ => Every.value ⟨less,go _ rfl rfl rfl rfl⟩
    exact Every.step fun _ _ => Every.either (fun _ => Every.value ⟨less,go _ rfl rfl rfl rfl⟩) fun _ => Every.value ⟨less,go _ rfl rfl rfl rfl⟩

theorem finished (copies : Slice bald_layout_types.CopyRelocation) (slots : Slice Slot) (of : Slice Std.Usize) (addresses : Slice Std.U64) (globals : Slice bald_resolve_types.Global) (lld : Bool) :
    Every (finish copies (slots,of,addresses) globals lld) fun after => after.val.length = copies.val.length ∧
      ∀ i c, copies.val[i]? = some c → ∃ c', after.val[i]? = some c' ∧ Finished slots.val of.val addresses.val i c c' := by

  unfold finish
  refine Every.step fun p hp => ?_
  obtain ⟨im,iter_back⟩ := p
  refine Every.step fun p hq => ?_
  obtain ⟨it,default_back⟩ := p
  refine Every.step fun e run => Every.value ?_
  cases ParseRun.same hp
  cases ParseRun.same hq
  unfold finish_loop at run
  exact loop_ok (fun x => ∃ n, Telling slots.val of.val addresses.val copies.val n x) (fun x => copies.val.length - x.1.iter.i)
    (fun e => e.iter.slice.val.length = copies.val.length ∧ ∀ i c, copies.val[i]? = some c → ∃ c', e.iter.slice.val[i]? = some c' ∧ Finished slots.val of.val addresses.val i c c')
    (by
      rintro ⟨it,back⟩ ⟨it',back'⟩ ⟨n,inv⟩ go
      obtain ⟨less,next⟩ := tell copies.val slots of addresses globals lld _ n inv _ go
      have a := inv.at_
      have b := next.at_
      dsimp only at a b ⊢
      exact ⟨⟨_,next⟩,by omega⟩)
    (by
      rintro ⟨it,back⟩ e ⟨n,inv⟩ go
      exact (tell copies.val slots of addresses globals lld _ n inv _ go).2)
    (⟨⟨copies,0⟩,0#usize⟩,fun e => e) _ ⟨0,⟨rfl,rfl,rfl,Nat.zero_le _,fun e size => ⟨size,fun _ _ => rfl,fun i c less => absurd less (Nat.not_lt_zero _)⟩⟩⟩ run

/-- A room has space that starts where the alignment allows, after everything before. -/
theorem placed (r : Slot) (end_ : Std.U64) (k : Nat) (power : r.alignment.val = 2^k) (fits : end_.val + r.alignment.val ≤ 2^64) :
    ∃ a, Slot.place_after r end_ = ok a ∧ end_.val ≤ a.val ∧ a.val < end_.val + r.alignment.val ∧ r.alignment.val ∣ a.val := by
  have pos : 0 < 2^k := Nat.two_pow_pos k
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 r.alignment 1#u64 (by show 1 ≤ r.alignment.val; omega)
  have mv : m.val = 2^k - 1 := by rw [← power]; exact mv
  have less : m.val < 2^64 := m.bv.isLt
  have top : (core.num.U64.wrapping_add end_ m).val = end_.val + m.val := by
    rw [show (core.num.U64.wrapping_add end_ m).val = (end_.val + m.val) % 2^64 by simp [core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  have invert : (~~~ m).val = (2^64 - 1) ^^^ m.val := by
    change (~~~ m.bv).toNat = _
    rw [← BitVec.allOnes_xor,BitVec.toNat_xor,BitVec.toNat_allOnes]
    rfl
  have two : r.alignment.val.isPowerOfTwo := ⟨k,power⟩
  refine ⟨core.num.U64.wrapping_add end_ m &&& ~~~m,?_,?_⟩
  · simp only [Slot.place_after,bald_arithmetic.align_up_pow2,core.num.U64.is_power_of_two,UScalar.is_power_of_two,two,decide_true,massert,ite_true,Std.bind_ok,bind_tc_ok,lift,sub,wrap]
  · have value : (core.num.U64.wrapping_add end_ m &&& ~~~m).val = (end_.val + m.val) / 2^k * 2^k := by
      rw [UScalar.val_and,invert,top,mv]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
      by_cases low : i < k
      · have : i < 64 := by
          have : 2^k ≤ 2^64 := by omega
          have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 this
          omega
        simp [low,this,Nat.not_le.2 low]
      · have low := Nat.le_of_not_lt low
        rw [Nat.sub_add_cancel low]
        by_cases high : i < 64
        · simp [low,high,Nat.not_lt.2 low]
        · have : (end_.val + (2^k-1)).testBit i = false := Nat.testBit_lt_two_pow ((by omega : end_.val + (2^k-1) < 2^64).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt high)))
          simp [this]
    rw [value,power,mv]
    have all := Nat.div_add_mod (end_.val + (2^k-1)) (2^k)
    have part := Nat.mod_lt (end_.val + (2^k-1)) pos
    rw [Nat.mul_comm] at all
    exact ⟨by omega,by omega,Nat.dvd_mul_left _ _⟩

/-- Each room gets one record of the loader, which copies an object as large as the room: that of one copy, or of another name of the address. -/
theorem one_record {l : List Source} {slots slots' : List Slot} {of : List Std.Usize} {aliases : List bald_layout_types.CopyAlias} {addresses : List Std.U64}
    {copies after : List bald_layout_types.CopyRelocation} (rooms : Rooms l slots of) (size : slots'.length = slots.length)
    (grown : ∀ s r, slots[s]? = some r → ∃ r', slots'[s]? = some r' ∧ Grown aliases of aliases.length s r r') (every : l.length = copies.length) (same : after.length = copies.length)
    (told : ∀ i c, copies[i]? = some c → ∃ c', after[i]? = some c' ∧ Finished slots' of addresses i c c') {s : Std.Usize} {r' : Slot} (room : slots'[s.val]? = some r')
    (used : r'.zero_initialized = false ∧ r'.size ≠ 0#u64) :
    (∃ (i : Nat) (c : bald_layout_types.CopyRelocation) (o : Source), of[i]? = some s ∧ after[i]? = some c ∧ c.duplicate = false ∧ l[i]? = some o ∧ o.size = r'.size ∧
        ∀ (j : Nat) (d : bald_layout_types.CopyRelocation), of[j]? = some s → after[j]? = some d → d.duplicate = false → j = i) ∨
      ∃ (k : Std.Usize) (a : bald_layout_types.CopyAlias), r'.largest = .Alias k ∧ aliases[k.val]? = some a ∧ a.size = r'.size ∧
        ∀ (j : Nat) (d : bald_layout_types.CopyRelocation), of[j]? = some s → after[j]? = some d → d.duplicate = true := by
  have record {j : Nat} {d : bald_layout_types.CopyRelocation} (x : of[j]? = some s) (y : after[j]? = some d) : d.duplicate = false ↔ Copied r' j := by
    have inside := (List.getElem?_eq_some_iff.1 y).1
    obtain ⟨d',z,f⟩ := told j _ (List.getElem?_eq_getElem (by omega))
    obtain rfl : d = d' := Option.some.inj (y.symm.trans z)
    obtain ⟨t,q,a,b,_,e⟩ := f.room
    obtain rfl : s = t := Option.some.inj (x.symm.trans a)
    obtain rfl : r' = q := Option.some.inj (room.symm.trans b)
    exact e
  have inside := (List.getElem?_eq_some_iff.1 room).1
  have there := List.getElem?_eq_getElem (l := slots) (i := s.val) (by omega)
  obtain ⟨q,x,g⟩ := grown s.val _ there
  obtain rfl : r' = q := Option.some.inj (room.symm.trans x)
  rcases g.whole with e | ⟨k,a,x,y,z,_⟩
  · obtain ⟨t,tv,_,_,_,k,o,x,y,z,w⟩ := rooms.led s.val _ there
    obtain rfl : t = s := UScalar.eq_of_val_eq tv
    rw [← e] at x w
    have small := (List.getElem?_eq_some_iff.1 y).1
    have at_ := List.getElem?_eq_getElem (l := after) (i := k.val) (by omega)
    refine .inl ⟨k.val,_,o,z,at_,(record z at_).2 ⟨used.1,used.2,k,rfl,x⟩,y,w,fun j d a b c => ?_⟩
    obtain ⟨_,_,k',e1,e2⟩ := (record a b).1 c
    rw [x] at e2
    cases e2; exact e1.symm
  · refine .inr ⟨k,a,x,y,z,fun j d b c => ?_⟩
    have := (record b c).not
    cases h : d.duplicate
    · obtain ⟨_,_,k',_,e2⟩ := (record b c).1 h
      rw [x] at e2; cases e2
    · rfl

#print axioms assigned
#print axioms aliased
#print axioms finished
#print axioms placed
#print axioms one_record
end CopyRooms

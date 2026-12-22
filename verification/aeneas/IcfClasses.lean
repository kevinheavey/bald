import Straight
import IcfPartition

/-! Buckets are intrusive lists, newest member first. Each member is the
earliest item with its value, so colliding hashes cannot merge two
classes or move a class to a later representative. -/
open Aeneas Aeneas.Std Result bald_icf_partition
namespace IcfClasses

set_option linter.unusedSimpArgs false

/-- A caller's equality test, as a pure function. -/
def test : core.ops.function.Fn (Nat → Nat → Bool) (Std.Usize × Std.Usize) Bool where
  FnMutInst := {
    FnOnceInst := { call_once := fun f (i,j) => ok (f i.val j.val) }
    call_mut := fun f (i,j) => ok (f i.val j.val,f) }
  call f := fun (i,j) => ok (f i.val j.val)

/-- `next` links the members `l` from `head`, each below the last. -/
def Chain (next : List Std.U32) : Std.U32 → Nat → List Nat → Prop
  | head, _, [] => head.val = Std.U32.max
  | head, bound, m :: rest => head.val = m ∧ m < bound ∧ m < Std.U32.max ∧
      ∃ link, next[m]? = some link ∧ Chain next link m rest

theorem narrow (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  have small : x.val < 2 ^ 32 := by scalar_tac
  rcases System.Platform.numBits_eq with b | b <;>
    simp only [UScalarTy.Usize_numBits_eq,b] <;> omega

theorem top : core.num.U32.MAX.val = Std.U32.max := by
  simp [core.num.U32.MAX,Std.U32.max,Std.U32.rMax,Std.U32.numBits]

theorem limit (x : Std.U32) : (x != core.num.U32.MAX) = decide (x.val ≠ Std.U32.max) := by
  rw [← top,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_iff]
  exact not_congr ⟨congrArg _,UScalar.eq_of_val_eq⟩

/-- The walk returns the first equal member, or the end marker. -/
theorem walked (i : Std.Usize) (next : Slice Std.U32) (eq : Nat → Nat → Bool) (l : List Nat)
    (head : Std.U32) (bound : Nat) (chain : Chain next.val head bound l) :
    representative_loop test i next eq head ⦃ r => r.val = (l.find? (eq i.val)).getD Std.U32.max ⦄ := by
  induction l generalizing head bound with
  | nil =>
    have stop : head.val = Std.U32.max := chain
    rw [representative_loop,loop.eq_def]
    simp [representative_loop.body,limit,stop]
  | cons m rest ih =>
    obtain ⟨at_,below,fits,link,linked,more⟩ := chain
    rw [representative_loop,loop.eq_def]
    have going : head.val ≠ Std.U32.max := by omega
    have read : Slice.index_usize next (UScalar.cast .Usize head) = ok link := by
      simp [Slice.index_usize,narrow,at_,linked]
    by_cases same : eq i.val m
    · simp [representative_loop.body,limit,going,lift,test,narrow,at_,same]
    · have run : representative_loop.body test i next eq head = ok (.cont link) := by
        have going' : m ≠ Std.U32.max := by omega
        simp [representative_loop.body,limit,going',lift,test,narrow,at_,same,read]
      have next' := ih link m more
      rw [representative_loop] at next'
      simp only [run,bind_ok,List.find?_cons_of_neg same]
      exact next'

theorem Chain.wider {next head b b' l} (h : Chain next head b l) (le : b ≤ b') :
    Chain next head b' l := by
  cases l with
  | nil => exact h
  | cons m rest => exact ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem Chain.kept {next head b l} (h : Chain next head b l) (i : Nat) (x : Std.U32) (le : b ≤ i) :
    Chain (next.set i x) head b l := by
  induction l generalizing head b with
  | nil => exact h
  | cons m rest ih =>
    obtain ⟨at_,below,fits,link,linked,more⟩ := h
    exact ⟨at_,below,fits,link,by rw [List.getElem?_set_ne (by omega)]; exact linked,
      ih more (by omega)⟩

variable {K B : Type} [DecidableEq K] [DecidableEq B]

/-- The earliest item with the same value. -/
def first (key : Nat → K) (i : Nat) : Nat := Nat.find (⟨i,rfl⟩ : ∃ j, key j = key i)

theorem first_key (key : Nat → K) (i : Nat) : key (first key i) = key i :=
  Nat.find_spec (⟨i,rfl⟩ : ∃ j, key j = key i)

theorem first_least (key : Nat → K) (i j : Nat) (same : key j = key i) : first key i ≤ j :=
  Nat.find_min' _ same

theorem first_same (key : Nat → K) (i j : Nat) (same : key j = key i) : first key j = first key i :=
  Nat.le_antisymm (first_least _ _ _ ((first_key key i).trans same.symm))
    (first_least _ _ _ ((first_key key j).trans same))

/-- The representatives below `i` that share a bucket, newest first. -/
def members (key : Nat → K) (bucket : K → B) (i : Nat) (b : B) : List Nat :=
  ((List.range i).filter fun j => bucket (key j) = b ∧ first key j = j).reverse

theorem found (key : Nat → K) (bucket : K → B) (i : Nat) :
    ((members key bucket i (bucket (key i))).find? fun j => key i = key j).getD Std.U32.max =
      if first key i = i then Std.U32.max else first key i := by
  have le := first_least key i i rfl
  cases h : (members key bucket i (bucket (key i))).find? fun j => key i = key j with
  | none =>
    have none := List.find?_eq_none.mp h (first key i)
    have own := first_same key i _ (first_key key i)
    simp [members,first_key,own] at none
    simp [show first key i = i by omega]
  | some m =>
    have eq := List.find?_some h
    have mem := List.mem_of_find?_eq_some h
    simp [members] at eq mem
    have is := first_same key i m eq.symm
    rw [mem.2.2] at is
    subst is
    simp [show first key i ≠ i by omega]

structure State (B : Type) where
  heads : B → Std.U32
  next : Slice Std.U32
  count : Std.Usize

/-- Every bucket's chain holds exactly its representatives. -/
def Holds (key : Nat → K) (bucket : K → B) (i : Nat) (s : State B) : Prop :=
  s.count.val = ((List.range i).filter fun j => first key j = j).length ∧
    ∀ b, Chain s.next.val (s.heads b) i (members key bucket i b)

/-- Offer items in order, storing each bucket's new head. -/
def visit (key : Nat → K) (bucket : K → B) : List Std.Usize → State B → Result (List Std.U32 × State B)
  | [], s => ok ([],s)
  | i :: rest, s => do
    let (id,head,next,count) ← representative test i (s.heads (bucket (key i.val))) s.next s.count
      (fun i j => decide (key i = key j))
    let (ids,s) ← visit key bucket rest ⟨fun c => if c = bucket (key i.val) then head else s.heads c,next,count⟩
    ok (id :: ids,s)

theorem placed (key : Nat → K) (bucket : K → B) (i : Std.Usize) (s : State B)
    (holds : Holds key bucket i.val s) (inside : i.val < s.next.val.length) (fits : i.val < Std.U32.max) :
    representative test i (s.heads (bucket (key i.val))) s.next s.count (fun i j => decide (key i = key j))
      ⦃ (id,head,next,count) => id.val = first key i.val ∧ next.val.length = s.next.val.length ∧
        Holds key bucket (i.val + 1)
          ⟨fun c => if c = bucket (key i.val) then head else s.heads c,next,count⟩ ⦄ := by
  obtain ⟨counted,chains⟩ := holds
  obtain ⟨r,run,is⟩ := Straight.result
    (walked i s.next (fun i j => decide (key i = key j)) _ _ _ (chains (bucket (key i.val))))
  rw [found] at is
  have le := first_least key i.val i.val rfl
  unfold representative
  simp only [run,bind_ok]
  by_cases new : first key i.val = i.val
  · rw [ite_eq_left new] at is
    have stop : r = core.num.U32.MAX := UScalar.eq_of_val_eq (is.trans top.symm)
    have small : (UScalar.cast .U32 i).val = i.val := by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
      have : Std.U32.max < 2 ^ 32 := by scalar_tac
      change i.val < 2 ^ 32
      omega
    have many : ((List.range i.val).filter fun j => first key j = j).length ≤ i.val := by
      simpa using List.length_filter_le (fun j => decide (first key j = j)) (List.range i.val)
    have room := s.next.property
    obtain ⟨c,add,wrap,sum⟩ := Straight.plusSize s.count 1#usize (by change s.count.val + 1 ≤ _; omega)
    have write : Slice.update s.next i (s.heads (bucket (key i.val))) =
        ok (.from (s.next.val.set i.val (s.heads (bucket (key i.val)))) (by simp)) := by
      simp [Slice.update,inside]
    simp only [stop,ite_true,lift,bind_ok,write,add,wrap,WP.spec_ok]
    refine ⟨small.trans new.symm,by simp,?_,?_⟩
    · change c.val = _
      have sum' : c.val = s.count.val + 1 := sum
      rw [sum',counted,List.range_succ,List.filter_append]
      simp [new]
    · intro b
      have old := (chains b).kept i.val (s.heads (bucket (key i.val))) (Nat.le_refl _)
      by_cases here : b = bucket (key i.val)
      · subst here
        simp only [ite_true,members,List.range_succ,List.filter_append]
        simp [new]
        refine ⟨small,by omega,fits,s.heads (bucket (key i.val)),by simp [inside],?_⟩
        simpa [members] using old
      · have away : ¬ bucket (key i.val) = b := fun e => here e.symm
        simp only [here,ite_false,members,List.range_succ,List.filter_append]
        simp [away]
        simpa [members] using old.wider (Nat.le_succ _)
  · rw [ite_eq_right new] at is
    have going : ¬ r = core.num.U32.MAX := fun e => by
      have := congrArg UScalar.val e
      rw [top] at this
      omega
    simp only [going,ite_false,WP.spec_ok]
    refine ⟨is,rfl,?_,?_⟩
    · rw [counted,List.range_succ,List.filter_append]
      simp [new]
    · intro b
      have same : (if b = bucket (key i.val) then s.heads (bucket (key i.val)) else s.heads b) = s.heads b := by
        split <;> simp_all
      simp only [same,members,List.range_succ,List.filter_append]
      simp [new]
      simpa [members] using (chains b).wider (Nat.le_succ _)

theorem visited (key : Nat → K) (bucket : K → B) (items : List Std.Usize) (start : Nat) (s : State B)
    (order : items.map UScalar.val = List.range' start items.length)
    (holds : Holds key bucket start s) (inside : start + items.length ≤ s.next.val.length)
    (fits : start + items.length ≤ Std.U32.max) :
    visit key bucket items s ⦃ (ids,s') =>
      ids.map UScalar.val = (List.range' start items.length).map (first key) ∧
      Holds key bucket (start + items.length) s' ⦄ := by
  induction items generalizing start s with
  | nil => simpa [visit] using holds
  | cons i rest ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order inside fits
    obtain ⟨rfl,order⟩ := order
    obtain ⟨⟨id,head,next,count⟩,run,is,len,after⟩ :=
      Straight.result (placed key bucket i s holds (by omega) (by omega))
    obtain ⟨⟨ids,s'⟩,more,are,done⟩ := Straight.result
      (ih (i.val + 1) ⟨fun c => if c = bucket (key i.val) then head else s.heads c,next,count⟩ order after
        (by simp only [len]; omega) (by omega))
    have whole : visit key bucket (i :: rest) s = ok (id :: ids,s') := by
      rw [visit,run,bind_ok]
      change (visit key bucket rest
        ⟨fun c => if c = bucket (key i.val) then head else s.heads c,next,count⟩ >>= fun x =>
          ok (id :: x.1,x.2)) = _
      rw [more]
      simp
    rw [whole,WP.spec_ok]
    refine ⟨by simp [is,are,List.range'_succ],?_⟩
    rw [List.length_cons,show i.val + (rest.length + 1) = i.val + 1 + rest.length by omega]
    exact done

/-- From empty buckets, every item gets the earliest equal item, whatever
the hash, and the count is the number of distinct values. -/
theorem partitioned (key : Nat → K) (bucket : K → B) (items : List Std.Usize) (next : Slice Std.U32)
    (order : items.map UScalar.val = List.range items.length)
    (inside : next.val.length = items.length) (fits : items.length ≤ Std.U32.max) :
    visit key bucket items ⟨fun _ => core.num.U32.MAX,next,0#usize⟩ ⦃ (ids,s) =>
      ids.map UScalar.val = (List.range items.length).map (first key) ∧
      s.count.val = ((List.range items.length).filter fun j => first key j = j).length ⦄ := by
  have start : Holds key bucket 0 ⟨fun _ => core.num.U32.MAX,next,0#usize⟩ :=
    ⟨by simp,fun _ => by simpa [members,Chain] using top⟩
  obtain ⟨⟨ids,s⟩,run,are,done⟩ := Straight.result
    (visited key bucket items 0 _ (by rw [order,List.range_eq_range']) start (by simp [inside]) (by simpa using fits))
  rw [run,WP.spec_ok]
  exact ⟨by rw [List.range_eq_range']; exact are,by simpa using done.1⟩

#print axioms walked
#print axioms partitioned
end IcfClasses

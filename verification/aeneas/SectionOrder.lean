import SectionKeys

/-! The order of the output sections of an x86-64 link without a linker script: sections without memory come last, and `.tbss`
comes before other zero-filled data. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order
open bald_layout_merge_types (OutputSection OutputSectionId)
open SectionKeys
namespace SectionOrder
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The sections that the numbers stand for have a rank, and permissions that a program can have. -/
def Ready (secs : Slice OutputSection) (order : List OutputSectionId) : Prop :=
  ∀ i ∈ order, ∃ s, secs.val[i.val]? = some s ∧ Ranked s ∧ Sound s

/-- What the layout of addresses and segments needs from the order. -/
structure Final (secs : Slice OutputSection) (order : List OutputSectionId) : Prop where
  front : order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → memory t → memory s
  threads : order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → zeros s → ¬ threads t

/-! # Sorting by a number -/

private theorem le_trans' {α : Type} (n : α → Nat) : ∀ a b c : α, decide (n a ≤ n b) = true → decide (n b ≤ n c) = true → decide (n a ≤ n c) = true := by
  intro a b c h k; simp only [decide_eq_true_eq] at *; omega

private theorem le_total' {α : Type} (n : α → Nat) : ∀ a b : α, (decide (n a ≤ n b) || decide (n b ≤ n a)) = true := by
  intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega

/-- A number that puts sections without memory, and zero-filled data after `.tbss`, at the end. -/
theorem final_of_number (secs : Slice OutputSection) (order : List OutputSectionId) (n : OutputSectionId → Nat)
    (last : ∀ a ∈ order, ∀ b ∈ order, ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → ¬ memory s → memory t → n b < n a)
    (after : ∀ a ∈ order, ∀ b ∈ order, ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → zeros s → threads t → n b < n a) :
    Final secs (order.mergeSort fun a b => decide (n a ≤ n b)) := by
  have sorted := List.pairwise_mergeSort (le_trans' n) (le_total' n) order
  have mem : ∀ a ∈ order.mergeSort fun a b => decide (n a ≤ n b), a ∈ order := fun a h => (List.mergeSort_perm _ _).subset h
  constructor
  · refine (List.pairwise_iff_forall_sublist.mpr fun {a b} h s t hs ht mt => ?_)
    have le := List.pairwise_iff_forall_sublist.mp sorted h
    by_contra ms
    have := last a (mem a (h.subset (by simp))) b (mem b (h.subset (by simp))) s t hs ht ms mt
    simp only [decide_eq_true_eq] at le; omega
  · refine (List.pairwise_iff_forall_sublist.mpr fun {a b} h s t hs ht zs tt => ?_)
    have le := List.pairwise_iff_forall_sublist.mp sorted h
    have := after a (mem a (h.subset (by simp))) b (mem b (h.subset (by simp))) s t hs ht zs tt
    simp only [decide_eq_true_eq] at le; omega

/-- Sorting by keys that are only known for the items. -/
theorem keyed_some {T K F : Type} [Inhabited K] (inst : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K) (f : F) (s : Slice T)
    (m : K → Nat) (P : T → K → Prop) (run : ∀ a ∈ s.val, ∃ k, inst.call_mut f a = ok (k,f) ∧ P a k)
    (law : ∀ x y, ord.cmp x y = ok (compare (m x) (m y))) :
    ∃ (key : T → K) (out : Slice T), (∀ a ∈ s.val, P a (key a)) ∧ alloc.slice.Slice.sort_by_key inst ord s f = ok out ∧
      out.val = s.val.mergeSort fun a b => decide (m (key a) ≤ m (key b)) := by
  classical
  let key (a : T) : K := if h : ∃ k, inst.call_mut f a = ok (k,f) ∧ P a k then h.choose else default
  have at_ : ∀ a ∈ s.val, inst.call_mut f a = ok (key a,f) ∧ P a (key a) := fun a h => by
    have e := run a h
    simp only [key,dite_eq_left e]; exact e.choose_spec
  obtain ⟨out,go,is⟩ := keyed inst ord f s key m (fun a h => (at_ a h).1) law
  exact ⟨key,out,fun a h => (at_ a h).2,go,is⟩

private theorem any_total {T F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) (s : Slice T)
    (run : ∀ a ∈ s.val, ∃ b, inst.call_mut f a = ok (b,f)) :
    ∃ b rest, core.slice.iter.IteratorSliceIter.any inst ⟨s,0⟩ f = ok (b,rest) := by
  classical
  let hit (a : T) : Bool := if h : ∃ b, inst.call_mut f a = ok (b,f) then h.choose else false
  obtain ⟨rest,go,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).any inst f hit (fun a h => by
    have e := run a (List.mem_of_mem_drop h)
    simp only [hit,dite_eq_left e]; exact e.choose_spec)
  exact ⟨_,rest,go⟩

/-! # The first sort -/

private theorem at_index (secs : Slice OutputSection) (i : OutputSectionId) (s : OutputSection) (h : secs.val[i.val]? = some s) :
    ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧ Slice.index_usize secs j = ok s := by
  have val : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  obtain ⟨low,is⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨UScalar.cast .Usize i,rfl,?_⟩
  obtain ⟨o,run,eq⟩ := Straight.result (Slice.index_usize_spec secs (UScalar.cast .Usize i) (by simp; exact low))
  rw [run,eq]; simp [val,is]

/-- What the number of a key says of its section. -/
private structure Marks (s : OutputSection) (n low high bound : Nat) : Prop where
  last : ¬ memory s → high ≤ n
  low : memory s → n < high
  zeros : zeros s → bound < n
  threads : threads s → n ≤ bound

private theorem marked {secs : Slice OutputSection} {order : List OutputSectionId} (n : OutputSectionId → Nat)
    {low high bound : Nat} (all : ∀ i ∈ order, ∀ s, secs.val[i.val]? = some s → Marks s (n i) low high bound) :
    Final secs (order.mergeSort fun a b => decide (n a ≤ n b)) := by
  apply final_of_number
  · intro a ha b hb s t hs ht ms mt
    exact Nat.lt_of_lt_of_le ((all b hb t ht).low mt) ((all a ha s hs).last ms)
  · intro a ha b hb s t hs ht zs tt
    exact Nat.lt_of_le_of_lt ((all b hb t ht).threads tt) ((all a ha s hs).zeros zs)

private theorem num_marks {s : OutputSection} {k : Key} (m : Major s k.1.val) : Marks s (num k) 0 204800 61951 := by
  have a : k.2.2.val < 256 := by scalar_tac
  have b : k.2.1.toNat ≤ 1 := by cases k.2.1 <;> decide
  unfold num
  exact ⟨fun h => by have := m.last h; omega,fun h => by have := m.low h; omega,fun h => by have := m.zeros h; omega,
    fun h => by have := m.threads h; omega⟩

/-- The order of a link by LLD's rules, or by GNU ld's before its notes move. -/
theorem sort_exact (lld : Bool) (secs : Slice OutputSection) (order : Slice OutputSectionId) (ready : Ready secs order.val)
    (gnu : lld = false → Total σ ∧ ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → Usual s) :
    ∃ out, sort lld secs order none 62#u16 = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  obtain ⟨key,out,is,go,eq⟩ := keyed_some (K := Key)
    (sort.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32BoolU8 lld)
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) ((secs,62#u16) : Slice OutputSection × Std.U16) order num
    (fun i k => ∀ s, secs.val[i.val]? = some s → Major s k.1.val) (fun i h => by
      obtain ⟨s,hs,r,o⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
      obtain ⟨k,run,m⟩ : ∃ k, key_for lld s 62#u16 = ok k ∧ Major s k.1.val := by
        cases lld with
        | true => exact lld_key s r o
        | false => exact gnu_key (gnu rfl).1 s r o ((gnu rfl).2 i h s hs)
      refine ⟨k,?_,fun s' h' => by rw [hs] at h'; cases h'; exact m⟩
      exact (Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans rfl))) num_cmp
  refine ⟨out,go,by rw [eq]; exact List.mergeSort_perm _ _,?_⟩
  rw [eq]
  exact marked (fun i => num (key i)) fun i h s hs => num_marks (is i h s hs)

private theorem no_wax {s : OutputSection} (o : Sound s) : s.flags &&& 7#u64 ≠ 7#u64 := by
  intro h
  have low : ∀ m : Std.U64, 7#u64 &&& m = m → s.flags &&& m = m := fun m e => by
    have g := h
    rw [UScalar.eq_equiv_bv_eq] at e g ⊢
    have e' : 7#64 &&& m.bv = m.bv := e
    show s.flags.bv &&& m.bv = m.bv
    calc s.flags.bv &&& m.bv = s.flags.bv &&& (7#64 &&& m.bv) := by rw [e']
      _ = (s.flags.bv &&& 7#64) &&& m.bv := by rw [BitVec.and_assoc]
      _ = 7#64 &&& m.bv := by rw [show s.flags.bv &&& 7#64 = 7#64 from g]
      _ = m.bv := e'
  have := o.split (by unfold memory; rw [low 2#u64 (by decide)]; decide) (by rw [low 1#u64 (by decide)]; decide)
  rw [low 4#u64 (by decide)] at this; exact absurd this (by decide)

private theorem mask3 : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
private theorem mask7 : (3#u64 ||| 4#u64 : Std.U64) = 7#u64 := by decide

variable {R : Type} (relro : core.ops.function.Fn R OutputSection Bool)

/-- The key without RELRO is the ordinary one: nothing here is both writable and code. -/
private theorem inner_run (secs : Slice OutputSection) (wax : Bool) (i : OutputSectionId) (s : OutputSection)
    (hs : secs.val[i.val]? = some s) (r : Ranked s) (o : Sound s) :
    ∃ k, sort_lld.closure_2.Insts.CoreOpsFunctionFnTupleOutputSectionIdTupleU32BoolU8.call relro
      ((secs,62#u16,wax) : Slice OutputSection × Std.U16 × Bool) i = ok k ∧ Major s k.1.val := by
  obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
  obtain ⟨k,run,m⟩ := lld_key s r o
  refine ⟨k,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans ?_)),m⟩
  cases wax with
  | false => rfl
  | true =>
    simp only [↓reduceIte,alloc_flag,write_flag,exec_flag,lift,bind_ok,mask3,mask7,no_wax o]

private theorem wide_marks {s : OutputSection} {k : Key} (m : Major s k.1.val) (b c : Bool) (v : Std.U32)
    (is : (v,b) = if s.flags &&& 7#u64 = 3#u64 ∧ c = true then (120#u32,decide (s.sh_type = 8#u32)) else (k.1,false)) :
    Marks s (wide (v,b,k)) 0 (800*2^41) (241*2^41 + 61951) := by
  have a : k.2.2.val < 256 := by scalar_tac
  have t : k.2.1.toNat ≤ 1 := by cases k.2.1 <;> decide
  have n := num_low k
  have mem7 : s.flags &&& 7#u64 = 3#u64 → memory s := fun h e => by
    rw [UScalar.eq_equiv_bv_eq] at h e
    have : (s.flags.bv &&& 7#64) &&& 2#64 = s.flags.bv &&& 2#64 := by rw [BitVec.and_assoc]; rfl
    rw [show s.flags.bv &&& 7#64 = 3#64 from h,show s.flags.bv &&& 2#64 = 0#64 from e] at this
    exact absurd this (by decide)
  split at is
  · rename_i hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj is
    have mem := mem7 hit.1
    unfold wide
    refine ⟨fun h => absurd mem h,fun _ => ?_,fun h => ?_,fun h => ?_⟩
    · have : (decide (s.sh_type = 8#u32)).toNat ≤ 1 := by cases decide (s.sh_type = 8#u32) <;> decide
      simp only [UScalar.ofNatCore_val_eq]; omega
    · have z := m.zeros h
      simp only [h.2.1,decide_true,Bool.toNat_true,UScalar.ofNatCore_val_eq]
      unfold num; omega
    · have z := m.threads h
      simp only [h.2.1,decide_true,Bool.toNat_true,UScalar.ofNatCore_val_eq]
      unfold num; omega
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj is
    unfold wide
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := m.last h; simp only [Bool.toNat_false]; omega
    · have := m.low h; simp only [Bool.toNat_false]; omega
    · have := m.zeros h; simp only [Bool.toNat_false]; omega
    · have := m.threads h; simp only [Bool.toNat_false]; omega

/-- LLD's order. `relro` is any test that says which sections become read-only after relocation. -/
theorem sort_lld_exact (secs : Slice OutputSection) (order : Slice OutputSectionId) (headerless : Bool) (f : R)
    (total : ∀ s ∈ secs.val, ∃ b, relro.call f s = ok b) (ready : Ready secs order.val) :
    ∃ out, sort_lld relro secs order 62#u16 headerless f = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  have inside : ∀ (i : OutputSectionId) s, secs.val[i.val]? = some s → s ∈ secs.val := fun i s h => List.mem_of_getElem? h
  obtain ⟨wax,rest,first⟩ := any_total (sort_lld.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdBool relro)
    secs order fun i h => by
      obtain ⟨s,hs,_⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
      refine ⟨decide (s.flags &&& 7#u64 = 7#u64),(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_)⟩
      simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,mask3,mask7]
  obtain ⟨tail,rest',second⟩ := any_total (sort_lld.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdBool relro)
    ((secs,f) : Slice OutputSection × R) order fun i h => by
      obtain ⟨s,hs,_⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
      obtain ⟨b,run⟩ := total s (inside i s hs)
      by_cases z : s.sh_type = bald_elf_types.SHT_NOBITS
      · refine ⟨b,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_)⟩
        simp only [OutputSection.is_nobits,z,decide_true,bind_ok,↓reduceIte,seek]
        exact (Straight.pass run _).trans rfl
      · refine ⟨false,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_)⟩
        simp only [OutputSection.is_nobits,z,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
  have plain : ∀ w : Bool, ∃ out, alloc.slice.Slice.sort_by_key
      (sort_lld.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdTupleU32BoolU8 relro)
      (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) order (secs,62#u16,w) = ok out ∧
      out.val.Perm order.val ∧ Final secs out.val := fun w => by
    obtain ⟨key,out,is,go,eq⟩ := keyed_some (K := Key)
      (sort_lld.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdTupleU32BoolU8 relro)
      (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8)
      ((secs,62#u16,w) : Slice OutputSection × Std.U16 × Bool) order num
      (fun i k => ∀ s, secs.val[i.val]? = some s → Major s k.1.val) (fun i h => by
        obtain ⟨s,hs,r,o⟩ := ready i h
        obtain ⟨k,run,m⟩ := inner_run relro secs w i s hs r o
        exact ⟨k,(Straight.pass run _).trans rfl,fun s' h' => by rw [hs] at h'; cases h'; exact m⟩) num_cmp
    refine ⟨out,go,by rw [eq]; exact List.mergeSort_perm _ _,?_⟩
    rw [eq]
    exact marked (fun i => num (key i)) fun i h s hs => num_marks (is i h s hs)
  have tailed : ∀ w : Bool, ∃ out, alloc.slice.Slice.sort_by_key
      (sort_lld.closure_4.Insts.CoreOpsFunctionFnMutTupleShared8OutputSectionIdTupleU32BoolTupleU32BoolU8 relro)
      (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8)) order (secs,(secs,62#u16,w),f) = ok out ∧
      out.val.Perm order.val ∧ Final secs out.val := fun w => by
    obtain ⟨key,out,is,go,eq⟩ := keyed_some (K := Std.U32 × Bool × Key)
      (sort_lld.closure_4.Insts.CoreOpsFunctionFnMutTupleShared8OutputSectionIdTupleU32BoolTupleU32BoolU8 relro)
      (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8))
      ((secs,(secs,62#u16,w),f) : Slice OutputSection × (Slice OutputSection × Std.U16 × Bool) × R) order wide
      (fun i k => ∀ s, secs.val[i.val]? = some s → Marks s (wide k) 0 (800*2^41) (241*2^41 + 61951)) (fun i h => by
        obtain ⟨s,hs,r,o⟩ := ready i h
        obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
        obtain ⟨k,run,m⟩ := inner_run relro secs w i s hs r o
        obtain ⟨b,test⟩ := total s (inside i s hs)
        obtain ⟨q,isQ,qv⟩ := Straight.result (U32.mul_spec (x := 30#u32) (y := 4#u32) (by scalar_tac))
        have isQ' : q = 120#u32 := UScalar.eq_of_val_eq (by rw [qv]; rfl)
        have nobits : (s.sh_type = bald_elf_types.SHT_NOBITS) = (s.sh_type = 8#u32) := by simp only [global_simps]
        by_cases rw_ : s.flags &&& 7#u64 = 3#u64
        · cases b with
          | true =>
            refine ⟨(120#u32,decide (s.sh_type = 8#u32),k),(Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans ?_)),
              fun s' h' => by rw [hs] at h'; cases h'; exact wide_marks m _ true _ (by simp [rw_])⟩
            simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,mask3,mask7,rw_,↓reduceIte]
            refine (Straight.pass test _).trans ?_
            simp only [↓reduceIte,isQ,wraps qv,isQ',lift,bind_ok,OutputSection.is_nobits,nobits]
          | false =>
            refine ⟨(k.1,false,k),(Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans ?_)),
              fun s' h' => by rw [hs] at h'; cases h'; exact wide_marks m _ false _ (by simp)⟩
            simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,mask3,mask7,rw_,↓reduceIte]
            refine (Straight.pass test _).trans ?_
            simp only [Bool.false_eq_true,↓reduceIte]
            rfl
        · refine ⟨(k.1,false,k),(Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans ?_)),
            fun s' h' => by rw [hs] at h'; cases h'; exact wide_marks m _ false _ (by simp)⟩
          simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,mask3,mask7,rw_,↓reduceIte]
          rfl) wide_cmp
    refine ⟨out,go,by rw [eq]; exact List.mergeSort_perm _ _,?_⟩
    rw [eq]
    exact marked (fun i => wide (key i)) is
  have start : core.slice.Slice.iter order = ok ⟨order,0⟩ := rfl
  have done_ : ∀ w : Bool, ∃ out, (if w then if tail then alloc.slice.Slice.sort_by_key
        (sort_lld.closure_4.Insts.CoreOpsFunctionFnMutTupleShared8OutputSectionIdTupleU32BoolTupleU32BoolU8 relro)
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd
          (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8)) order (secs,(secs,62#u16,w),f)
      else alloc.slice.Slice.sort_by_key
        (sort_lld.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdTupleU32BoolU8 relro)
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) order (secs,62#u16,w)
      else if tail then if tail then alloc.slice.Slice.sort_by_key
        (sort_lld.closure_4.Insts.CoreOpsFunctionFnMutTupleShared8OutputSectionIdTupleU32BoolTupleU32BoolU8 relro)
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd
          (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8)) order (secs,(secs,62#u16,w),f)
        else alloc.slice.Slice.sort_by_key
        (sort_lld.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdTupleU32BoolU8 relro)
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) order (secs,62#u16,w)
      else sort true secs order none 62#u16) = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := fun w => by
    cases w <;> cases tail
    · simpa using sort_exact (σ := σ) true secs order ready (fun h => by cases h)
    · simpa using tailed false
    · simpa using plain true
    · simpa using tailed true
  unfold sort_lld
  simp only [start,bind_ok,second,uncurry]
  cases headerless with
  | true => simpa using done_ false
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,first,bind_ok,uncurry]
    exact done_ wax

/-! # The later sorts -/

private theorem either_way {α : Type} : ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l → a ≠ b → [a,b].Sublist l ∨ [b,a].Sublist l
  | [], _, _, h, _, _ => by cases h
  | x :: xs, a, b, ha, hb, ne => by
    rcases List.mem_cons.mp ha with rfl | ia
    · rcases List.mem_cons.mp hb with rfl | ib
      · exact absurd rfl ne
      · exact Or.inl ((List.singleton_sublist.mpr ib).cons_cons _)
    · rcases List.mem_cons.mp hb with rfl | ib
      · exact Or.inr ((List.singleton_sublist.mpr ia).cons_cons _)
      · exact (either_way ia ib ne).imp (·.cons _) (·.cons _)

private theorem one_way {α : Type} : ∀ {l : List α} {a b : α}, l.Nodup → [a,b].Sublist l → ¬ [b,a].Sublist l
  | [], _, _, _, h => by cases h
  | x :: xs, a, b, nodup, h => by
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nodup
    intro k
    cases h with
    | cons _ h =>
      cases k with
      | cons _ k => exact one_way rest h k
      | cons_cons _ k => exact out (h.subset (by simp))
    | cons_cons _ h =>
      cases k with
      | cons _ k => exact out (k.subset (by simp))
      | cons_cons _ k => exact out (h.subset (by simp))

/-- The class of a section when read-only data comes before code. -/
def lane (s : OutputSection) : Nat :=
  if s.flags &&& 2#u64 = 0#u64 then 3 else if s.flags &&& 1#u64 ≠ 0#u64 then 2 else if s.flags &&& 4#u64 ≠ 0#u64 then 1 else 0

private theorem lane_run (secs : Slice OutputSection) (i : OutputSectionId) (s : OutputSection) (hs : secs.val[i.val]? = some s) :
    ∃ k : Std.I32, sort_read_only_first.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdI32.call_mut secs i = ok (k,secs) ∧
      k.val = (lane s : Int) := by
  obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
  unfold lane
  by_cases a : s.flags &&& 2#u64 = 0#u64
  · refine ⟨3#i32,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_),by simp [a]⟩
    simp only [alloc_flag,lift,bind_ok,a,↓reduceIte]
  by_cases b : s.flags &&& 1#u64 = 0#u64
  · by_cases c : s.flags &&& 4#u64 = 0#u64
    · refine ⟨0#i32,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_),by simp [a,b,c]⟩
      simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,a,b,c,bne_self_eq_false,bne_iff_ne,ne_eq,not_false_eq_true,not_true_eq_false,Bool.false_eq_true,↓reduceIte]
    · refine ⟨1#i32,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_),by simp [a,b,c]⟩
      simp only [alloc_flag,write_flag,exec_flag,lift,bind_ok,a,b,c,bne_self_eq_false,bne_iff_ne,ne_eq,not_false_eq_true,not_true_eq_false,Bool.false_eq_true,↓reduceIte]
  · refine ⟨2#i32,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ?_),by simp [a,b]⟩
    simp only [alloc_flag,write_flag,lift,bind_ok,a,b,bne_iff_ne,ne_eq,not_false_eq_true,↓reduceIte]

/-- Read-only data before code keeps the rest in order. -/
theorem read_only_first (secs : Slice OutputSection) (order : Slice OutputSectionId) (ready : Ready secs order.val)
    (nodup : order.val.Nodup) (final : Final secs order.val) :
    ∃ out, sort_read_only_first secs order = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  obtain ⟨key,out,is,go,eq⟩ := keyed_some (K := Std.I32)
    sort_read_only_first.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdI32 core.cmp.OrdI32 secs order (fun k => (k.val + 2^31).toNat)
    (fun i k => ∀ s, secs.val[i.val]? = some s → k.val = (lane s : Int)) (fun i h => by
      obtain ⟨s,hs,_⟩ := ready i h
      obtain ⟨k,run,is⟩ := lane_run secs i s hs
      exact ⟨k,run,fun s' h' => by rw [hs] at h'; cases h'; exact is⟩) (fun x y => by
      have a : -2^31 ≤ x.val := by scalar_tac
      have b : -2^31 ≤ y.val := by scalar_tac
      change ok (compare x.val y.val) = _
      congr 1
      rcases lt_trichotomy x.val y.val with h | h | h
      · rw [compare_lt_iff_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
      · rw [h,compare_eq_iff_eq.mpr rfl,Nat.compare_eq_eq.mpr rfl]
      · rw [compare_gt_iff_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)])
  have value : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → ((key i).val + 2^31).toNat = lane s + 2^31 := fun i h s hs => by
    rw [is i h s hs]; omega
  have perm := List.mergeSort_perm order.val fun a b => decide (((key a).val + 2^31).toNat ≤ ((key b).val + 2^31).toNat)
  refine ⟨out,go,by rw [eq]; exact perm,?_⟩
  rw [eq]
  have sorted := List.pairwise_mergeSort (le_trans' fun a => ((key a).val + 2^31).toNat) (le_total' fun a => ((key a).val + 2^31).toNat) order.val
  constructor
  · refine List.pairwise_iff_forall_sublist.mpr fun {a b} h s t hs ht mt => ?_
    have le := List.pairwise_iff_forall_sublist.mp sorted h
    rw [decide_eq_true_eq,value a (perm.subset (h.subset (by simp))) s hs,value b (perm.subset (h.subset (by simp))) t ht] at le
    unfold memory at mt ⊢
    intro none_
    unfold lane at le
    rw [ite_eq_left none_,ite_eq_right mt] at le
    split at le <;> [skip;split at le] <;> omega
  · refine List.pairwise_iff_forall_sublist.mpr fun {a b} h s t hs ht zs tt => ?_
    have ha := perm.subset (h.subset (by simp : a ∈ [a,b]))
    have hb := perm.subset (h.subset (by simp : b ∈ [a,b]))
    obtain ⟨s',hs',_,os⟩ := ready a ha
    obtain ⟨t',ht',_,ot⟩ := ready b hb
    rw [hs] at hs'; cases hs'
    rw [ht] at ht'; cases ht'
    have ls : lane s = 2 := by unfold lane; rw [ite_eq_right zs.1,ite_eq_left (os.writable zs.1 zs.2.1)]
    have lt : lane t = 2 := by unfold lane; rw [ite_eq_right tt.1,ite_eq_left (ot.writable tt.1 tt.2.1)]
    have ne : a ≠ b := by
      rintro rfl; rw [hs] at ht; cases ht; exact tt.2.2 zs.2.2
    rcases either_way ha hb ne with k | k
    · exact List.pairwise_iff_forall_sublist.mp final.threads k s t hs ht zs tt
    · have back := List.pair_sublist_mergeSort (le_trans' fun a => ((key a).val + 2^31).toNat) (le_total' fun a => ((key a).val + 2^31).toNat)
        (by rw [decide_eq_true_eq,value a ha s hs,value b hb t ht,ls,lt]) k
      exact one_way (perm.nodup_iff.mpr nodup) h back

/-- `--execute-only` changes the order only in this way. -/
theorem execute_only (secs : Slice OutputSection) (order : Slice OutputSectionId) (ready : Ready secs order.val)
    (nodup : order.val.Nodup) (final : Final secs order.val) :
    ∃ out, sort_execute_only secs order = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  have shift : ∀ (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 32), ∃ v, 1#u32 <<< k = ok v := fun k h => ⟨_,Straight.shl _ _ h⟩
  obtain ⟨x,isX⟩ : ∃ v, bald_elf_types.PF_X = ok v := by unfold bald_elf_types.PF_X; exact shift _ (by decide)
  obtain ⟨w,isW⟩ : ∃ v, bald_elf_types.PF_W = ok v := by unfold bald_elf_types.PF_W; exact shift _ (by decide)
  obtain ⟨r,isR⟩ : ∃ v, bald_elf_types.PF_R = ok v := by unfold bald_elf_types.PF_R; exact shift _ (by decide)
  have perm : ∀ s : OutputSection, ∃ v, s.perm_for true = ok v := fun s => by
    obtain ⟨v,run⟩ : ∃ v, s.perm = ok v := by
      unfold OutputSection.perm bald_layout_merge_types.segment_perm
      simp only [isX,isW,isR,write_flag,exec_flag,lift,bind_ok]
      split <;> simp only [bind_ok] <;> split <;> exact ⟨_,rfl⟩
    unfold OutputSection.perm_for
    simp only [run,bald_layout_merge_types.LoadPermissions.bits,isR,lift,bind_ok,↓reduceIte]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨b,rest,test⟩ := any_total sort_execute_only.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdBool secs order fun i h => by
    obtain ⟨s,hs,_⟩ := ready i h
    obtain ⟨j,isJ,seek⟩ := at_index secs i s hs
    obtain ⟨v,run⟩ := perm s
    exact ⟨_,(Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans ((Straight.pass isX _).trans rfl)))⟩
  have start : core.slice.Slice.iter order = ok ⟨order,0⟩ := rfl
  unfold sort_execute_only
  simp only [start,bind_ok,test,uncurry]
  cases b with
  | true => simpa using read_only_first secs order ready nodup final
  | false => exact ⟨order,by simp,List.Perm.refl _,final⟩

/-- LLD's order for a link with the default options. -/
theorem lld_order (secs : Slice OutputSection) (order : Slice OutputSectionId) (headerless separate : Bool) (f : R)
    (total : ∀ s ∈ secs.val, ∃ b, relro.call f s = ok b) (ready : Ready secs order.val) (nodup : order.val.Nodup) :
    ∃ out, (do
      let order ← sort_lld relro secs order 62#u16 headerless f
      let order ← sort_execute_only secs order
      if separate then ok order else sort_read_only_first secs order) = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  have again : ∀ {out : Slice OutputSectionId}, out.val.Perm order.val → Ready secs out.val := fun p i h => ready i (p.subset h)
  obtain ⟨a,one,pa,fa⟩ := sort_lld_exact (σ := σ) relro secs order headerless f total ready
  obtain ⟨b,two,pb,fb⟩ := execute_only secs a (again pa) (pa.nodup_iff.mpr nodup) fa
  cases separate with
  | true => exact ⟨b,by simp [one,two],pb.trans pa,fb⟩
  | false =>
    obtain ⟨c,three,pc,fc⟩ := read_only_first secs b (again (pb.trans pa)) ((pb.trans pa).nodup_iff.mpr nodup) fb
    exact ⟨c,by simp [one,two,three],(pc.trans pb).trans pa,fc⟩

#print axioms sort_exact
#print axioms sort_lld_exact
#print axioms read_only_first
#print axioms execute_only
#print axioms lld_order
end SectionOrder

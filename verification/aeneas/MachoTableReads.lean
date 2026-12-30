import MachoDyld
import MachoOpcodeReads
import MachoOpcodeBindReads
import MachoOpcodeSorted
import ParLaws
import ParFold

/-! The tables of rebases and bindings for older systems hold the rows that Bald gives, whatever their order. -/
open Aeneas Aeneas.Std Result bald_macho_dyld LinkBytes
open CoreLink (At require)
open SharedTypes.bald_macho_opcodes (Rebase Bind WeakBind)
open MachoLink (View)
open MachoOpcodeReads (Fits address)
open MachoOpcodeBindReads (Sound Weak wanted shared spell)
open MachoOpcodeWeak (Text before)
open ParFold (same)
open PartialLoop (bound)
namespace MachoTableReads
set_option linter.unusedSimpArgs false

/-! ## Orders -/

/-- How two texts compare. -/
def rank : List Std.U8 → List Std.U8 → Ordering
  | a :: s, b :: t => if a = b then rank s t else compare a.val b.val
  | s, t => compare s.length t.length

theorem rank_lt : ∀ s t : List Std.U8, rank s t = .lt ↔ before s t = true
  | [], [] => by simp [rank,before]
  | [], _ :: _ => by simp [rank,before,Nat.compare_eq_lt]
  | _ :: _, [] => by simp [rank,before,Nat.compare_eq_lt]
  | a :: s, b :: t => by
    simp only [rank,before]
    split
    · exact rank_lt s t
    · simp [Nat.compare_eq_lt]

theorem rank_eq : ∀ {s t : List Std.U8}, rank s t = .eq → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rank,Nat.compare_eq_eq] at h
  | _ :: _, [], h => by simp [rank,Nat.compare_eq_eq] at h
  | a :: s, b :: t, h => by
    simp only [rank] at h
    split at h
    · rename_i e; rw [e,rank_eq h]
    · rename_i e; exact absurd (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h)) e

theorem rank_self (s : List Std.U8) : rank s s = .eq := by
  induction s with
  | nil => simp [rank]
  | cons a s ih => simpa [rank] using ih

private theorem byte' (a b : Std.U8) : core.cmp.OrdU8.cmp a b = ok (compare a.val b.val) := rfl

private theorem other {a b : Std.U8} (h : a ≠ b) : compare a.val b.val ≠ .eq := fun e => h (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp e))

theorem text_cmp (s t : alloc.vec.Vec Std.U8) : alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global core.cmp.OrdU8 s t = ok (rank s.val t.val) := by
  unfold alloc.vec.Vec.Insts.CoreCmpOrd.cmp
  generalize s.val = x
  generalize t.val = y
  have : ∀ x y : List Std.U8, ((x.zip y).foldr (fun (p : Std.U8 × Std.U8) rest => do
      let o ← core.cmp.OrdU8.cmp p.1 p.2
      if o = Ordering.eq then rest else ok o) (ok (compare x.length y.length))) = ok (rank x y) := by
    intro x
    induction x with
    | nil => intro y; cases y <;> simp [rank]
    | cons a s ih =>
      intro y
      cases y with
      | nil => simp [rank]
      | cons b t =>
        simp only [List.zip_cons_cons,List.foldr_cons,byte',bind_ok,rank,List.length_cons]
        by_cases e : a = b
        · subst e
          have := ih t
          simpa [Nat.compare_eq_ite_lt] using this
        · simp [other e,e]
  exact this x y

/-! ## Sorting keeps the rows -/

theorem segment_cmp (a b : bald_macho_ids.OutputSegmentId) : bald_macho_ids.OutputSegmentId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := rfl
theorem offset_cmp (a b : Std.U64) : core.cmp.OrdU64.cmp a b = ok (compare a.val b.val) := rfl

private theorem stable_perm {α : Type} {cmp : α → α → Result Ordering} {s : Slice α} {below : α → α → Bool} (law : bald_par.sort.Order cmp s.val below) :
    ∃ w, bald_par.sort.stable cmp s = ok w ∧ w.val.Perm s.val := by
  obtain ⟨o,run,is⟩ := ParLaws.stable_ok law
  exact ⟨o,run,by rw [is]; exact List.mergeSort_perm ..⟩

theorem rebases_perm (s : Slice Rebase) : ∃ w, alloc.slice.Slice.sort_by_key
    encode_rebase_for_width.closure.Insts.CoreOpsFunctionFnMutTupleShared0RebasePairOutputSegmentIdU64
    (Pair.Insts.CoreCmpOrd bald_macho_ids.OutputSegmentId.Insts.CoreCmpOrd core.cmp.OrdU64) s () = ok w ∧ w.val.Perm s.val := by
  refine stable_perm (below := fun a b => decide (a.seg.val < b.seg.val ∨ a.seg.val = b.seg.val ∧ a.seg_off.val < b.seg_off.val)) ⟨?_,?_,?_⟩
  · intro a _ b _
    simp only [encode_rebase_for_width.closure.Insts.CoreOpsFunctionFnMutTupleShared0RebasePairOutputSegmentIdU64,
      encode_rebase_for_width.closure.Insts.CoreOpsFunctionFnMutTupleShared0RebasePairOutputSegmentIdU64.call_mut,bind_ok,uncurry_apply_pair,
      Pair.Insts.CoreCmpOrd,core.tuple.OrdPair.cmp,show bald_macho_ids.OutputSegmentId.Insts.CoreCmpOrd.cmp a.seg b.seg = _ from segment_cmp _ _]
    rcases Nat.lt_trichotomy a.seg.val b.seg.val with h | h | h
    · exact ⟨.lt,by simp [Nat.compare_eq_lt.mpr h],by simp [h]⟩
    · exact ⟨compare a.seg_off.val b.seg_off.val,by simp [Nat.compare_eq_eq.mpr h,offset_cmp],by simp [h,Nat.compare_eq_lt]⟩
    · exact ⟨.gt,by simp [Nat.compare_eq_gt.mpr h],by simp; omega⟩
  · intro a _ b _ h; simp at h ⊢; omega
  · intro a _ b _ c _ h k; simp at h k ⊢; omega

/-- The order of the rows by name, then by place. -/
def first (a b : WeakBind) : Bool :=
  before a.name.val b.name.val || (decide (a.name.val = b.name.val) && decide (a.seg.val < b.seg.val ∨ a.seg.val = b.seg.val ∧ a.seg_off.val < b.seg_off.val))

theorem before_irrefl (s : Text) : before s s = false := by simp [MachoOpcodeSorted.before_key]
theorem before_asymm {s t : Text} (h : before s t = true) : before t s = false := MachoOpcodeSorted.le_before h
theorem before_total {s t : Text} (h : before s t = false) (k : before t s = false) : s = t := by
  apply rank_eq
  have := (rank_lt s t).not.mpr (by simp [h])
  cases e : rank s t with
  | lt => exact absurd e this
  | eq => rfl
  | gt =>
    rw [MachoOpcodeSorted.before_key,decide_eq_false_iff_not,not_lt] at h k
    have : MachoOpcodeSorted.key s = MachoOpcodeSorted.key t := le_antisymm k h
    have : s = t := List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) this
    rw [this,rank_self] at e; cases e

theorem weak_perm (s : Slice WeakBind) : ∃ w, alloc.slice.Slice.sort_by
    encode_weak_bind.closure.Insts.CoreOpsFunctionFnMutPairShared2WeakBindShared3WeakBindOrdering s () = ok w ∧ w.val.Perm s.val := by
  refine stable_perm (below := first) ⟨?_,?_,?_⟩
  · intro a _ b _
    simp only [encode_weak_bind.closure.Insts.CoreOpsFunctionFnMutPairShared2WeakBindShared3WeakBindOrdering,
      encode_weak_bind.closure.Insts.CoreOpsFunctionFnMutPairShared2WeakBindShared3WeakBindOrdering.call_mut,bind_ok,uncurry_apply_pair,
      core.tuple.OrdTriple.cmp,core.tuple.OrdPair.cmp,Shared0A.Insts.CoreCmpOrd,Shared0A.Insts.CoreCmpOrd.cmp,alloc.vec.Vec.Insts.CoreCmpOrd,text_cmp,
      show bald_macho_ids.OutputSegmentId.Insts.CoreCmpOrd.cmp a.seg b.seg = _ from segment_cmp _ _]
    cases e : rank a.name.val b.name.val with
    | lt => exact ⟨.lt,by simp,by simp [first,(rank_lt _ _).mp e]⟩
    | gt =>
      refine ⟨.gt,by simp,?_⟩
      have n : before a.name.val b.name.val = false := by
        cases h : before a.name.val b.name.val with
        | false => rfl
        | true => rw [(rank_lt _ _).mpr h] at e; cases e
      have d : a.name.val ≠ b.name.val := fun h => by rw [h,rank_self] at e; cases e
      simp [first,n,d]
    | eq =>
      have d := rank_eq e
      simp only [first,d,before_irrefl,Bool.false_or,decide_true,Bool.true_and]
      rcases Nat.lt_trichotomy a.seg.val b.seg.val with h | h | h
      · exact ⟨.lt,by simp [Nat.compare_eq_lt.mpr h],by simp [h]⟩
      · exact ⟨compare a.seg_off.val b.seg_off.val,by simp [Nat.compare_eq_eq.mpr h,offset_cmp],by simp [h,Nat.compare_eq_lt]⟩
      · exact ⟨.gt,by simp [Nat.compare_eq_gt.mpr h],by simp; omega⟩
  · intro a _ b _ h
    simp only [first,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not] at h ⊢
    rcases h with h | ⟨e,h⟩
    · exact ⟨before_asymm h,.inl fun e => by rw [e,before_irrefl] at h; cases h⟩
    · exact ⟨by rw [e,before_irrefl],.inr (by omega)⟩
  · intro a _ b _ c _ h k
    simp only [first,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not] at h k ⊢
    refine ⟨MachoOpcodeSorted.Le.trans h.1 k.1,?_⟩
    by_cases e : c.name.val = a.name.val
    · refine .inr ?_
      have ab : b.name.val = a.name.val := before_total h.1 (e ▸ k.1)
      have h' := h.2.resolve_left fun n => n ab
      have k' := k.2.resolve_left fun n => n (e.trans ab.symm)
      omega
    · exact .inl e

private theorem slice_eq {a b : Slice Std.U8} : a.val = b.val ↔ a = b := (Slice.eq_iff a b).symm

private theorem text_eq (a b : Slice Std.U8) : (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)).eq a b =
    ok (decide (a = b)) := by
  have same_text : (a.val.map UScalar.val == b.val.map UScalar.val) = decide (a = b) := by
    have inj := (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) : Function.Injective (List.map (UScalar.val (ty := .U8))))
    rw [Bool.eq_iff_iff]; simp [inj.eq_iff,slice_eq]
  simp [core.cmp.PartialEqShared,core.cmp.impls.PartialEqShared.eq,Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq_u8,same_text]

/-- The names of definitions are sorted, each once. -/
theorem strong_right {v l : Slice (Slice Std.U8)} (is : l.val = v.val) : ∃ s w,
    core.slice.Slice.sort_unstable (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8)) l = ok s ∧
    alloc.vec.Vec.dedup (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) ⟨s⟩ = ok w ∧
    (w.val.map (·.val)).Pairwise (fun x y => before y x = false) ∧ (w.val.map (·.val)).Nodup ∧ ∀ x, x ∈ w.val ↔ x ∈ v.val := by
  classical
  obtain ⟨s,sort,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec
    (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8)) l (fun a b => before a.val b.val)
    ⟨fun a b => MachoOpcodeWeak.precedes a b,fun a b h => before_asymm h,fun a b c h k => MachoOpcodeSorted.Le.trans h k⟩)
  have from_ : (⟨s⟩ : alloc.vec.Vec (Slice Std.U8)).val = s.val := by simp [alloc.vec.Vec.val]
  have anti : Std.Antisymm (fun x y : Slice Std.U8 => before y.val x.val = false) := ⟨fun a b h k => slice_eq.mp (before_total k h)⟩
  obtain ⟨w,dedup,out⟩ := Straight.result (alloc.vec.Vec.dedup_sorted (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))
    text_eq (fun x y : Slice Std.U8 => before y.val x.val = false) ⟨s⟩ (by rw [from_]; exact sorted))
  refine ⟨s,w,sort,dedup,?_,?_,?_⟩
  · rw [out,List.pairwise_map]
    exact (from_ ▸ sorted).sublist (List.dedup_sublist _)
  · rw [out]
    exact (List.nodup_map_iff fun a b h => slice_eq.mp h).mpr (List.nodup_dedup _)
  · intro x
    rw [out,List.mem_dedup,from_,perm.mem_iff,is]

/-! ## The tables -/

private theorem fresh (n : Std.Usize) : (alloc.vec.Vec.with_capacity Std.U8 n).val = [] := rfl
private theorem deref {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- The rebases are written, and how. -/
theorem rebases_runs {v : alloc.vec.Vec Rebase}
    (room : ∀ first rest, (first :: rest).Perm v.val → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max)
    (sound : ∀ r ∈ v.val, r.seg.val ≤ 15 ∧ r.seg_off.val+8 ≤ Std.U64.max) :
    ∃ w, encode_rebase_for_width v .Bits64 = ok (.Ok w) ∧
      (v.val = [] ∧ w.val = [] ∨ ∃ x xs n, (x :: xs).Perm v.val ∧ bytes w.val = MachoOpcodeRebase.stream 8 x xs ++ MachoOpcodeRebase.zeros n) := by
  unfold encode_rebase_for_width
  obtain ⟨s,sort,perm⟩ := rebases_perm v.slice
  replace perm : s.val.Perm v.val := perm
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair,sort]
  have list : (alloc.vec.Vec.deref (⟨s⟩ : alloc.vec.Vec Rebase)).val = s.val := deref _
  unfold core.slice.Slice.split_first
  split
  · rename_i none_
    rw [list] at none_
    rw [none_] at perm
    exact ⟨alloc.vec.Vec.new _,by simp only [bind_ok],.inl ⟨perm.symm.eq_nil,rfl⟩⟩
  · rename_i x xs cons
    rw [list] at cons
    rw [cons] at perm
    simp only [bind_ok,uncurry_apply_pair]
    have all : ∀ r ∈ x :: xs, r ∈ v.val := fun r m => perm.subset m
    have width : (IScalar.hcast .U64 (Aeneas.Std.Discriminant.read_discriminant PointerWidth.Bits64) : Std.U64).val = 8 := by
      simp [Aeneas.Std.Discriminant.read_discriminant,PointerWidth.read_discriminant]
    obtain ⟨z,n,put,few,-,wrote⟩ := MachoOpcodeRebase.put_rebases (out := alloc.vec.Vec.new Std.U8) (first := x)
      (rest := .from xs (by have := s.property; rw [cons] at this; simp at this; omega))
      (stride := IScalar.hcast .U64 (Aeneas.Std.Discriminant.read_discriminant PointerWidth.Bits64))
      (fun r m => (sound r (all r (by simpa using m))).1) (fun r m => by rw [width]; exact (sound r (all r (by simpa using m))).2)
      (by
        have := s.property
        have big : Std.Usize.max ≤ Std.U64.max := by
          rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.U64.max,Std.Usize.numBits,Std.U64.numBits,h]
        rw [cons,List.length_cons] at this
        rw [Slice.from_val]; omega) (by
        rw [width,Slice.from_val]
        have := room x xs perm
        simpa using this)
    simp only [width,Slice.from_val,bytes,List.map_nil] at wrote
    refine ⟨z,?_,.inr ⟨x,xs,n,perm,by simpa [bytes] using wrote⟩⟩
    erw [put]
    simp only [bind_ok,uncurry_apply_pair]

theorem rebases_written {v : alloc.vec.Vec Rebase} {w : alloc.vec.Vec Std.U8} (run : encode_rebase_for_width v .Bits64 = ok (.Ok w))
    (room : ∀ first rest, (first :: rest).Perm v.val → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max)
    (sound : ∀ r ∈ v.val, r.seg.val ≤ 15 ∧ r.seg_off.val+8 ≤ Std.U64.max) :
    v.val = [] ∧ w.val = [] ∨ ∃ x xs n, (x :: xs).Perm v.val ∧ bytes w.val = MachoOpcodeRebase.stream 8 x xs ++ MachoOpcodeRebase.zeros n := by
  obtain ⟨z,ran,is⟩ := rebases_runs room sound
  cases same (ran.symm.trans run); exact is

/-- **The table of rebases** says where each row is, and nothing else. -/
theorem rebases_right {v : alloc.vec.Vec Rebase} {w : alloc.vec.Vec Std.U8} (run : encode_rebase_for_width v .Bits64 = ok (.Ok w))
    (room : ∀ first rest, (first :: rest).Perm v.val → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max)
    {b : ByteArray} {view : View} {t : MachoLink.Table} (held : At b t.offset (bytes w.val)) (size : t.size = w.val.length)
    (sound : ∀ r ∈ v.val, r.seg.val ≤ 15 ∧ Fits view r.seg.val r.seg_off.val ∧ r.seg_off.val+8 ≤ Std.U64.max)
    (stored : ∀ r ∈ v.val, ∃ q, view.position (address view r.seg.val r.seg_off.val) 8 = some q ∧ q+8 ≤ b.size) :
    ∃ ps, MachoLink.Image.rebases b view t = .ok ps ∧ (ps.toList.map (·.address)).Perm (v.val.map fun r => address view r.seg.val r.seg_off.val) := by
  rcases rebases_written run room (fun r m => ⟨(sound r m).1,(sound r m).2.2⟩) with ⟨none_,empty⟩ | ⟨x,xs,n,perm,wrote⟩
  · refine ⟨#[],?_,by simp [none_]⟩
    have bound := held.bound
    rw [empty] at size bound
    simp at size bound
    unfold MachoLink.Image.rebases
    simp [size,bound,require,MachoLink.Image.rebaseFrom,Except.bind,Except.pure]
  · have all : ∀ r ∈ x :: xs, r ∈ v.val := fun r m => perm.subset m
    obtain ⟨ps,read,is⟩ := MachoOpcodeReads.rebases_read (n := n) (first := x) (rest := xs) (wrote ▸ held)
      (by rw [size]; have := congrArg ByteArray.size wrote; simpa [MachoOpcodeRebase.zeros_size] using this) (fun r m => (sound r (all r m)).1)
      (fun r m => ⟨(sound r (all r m)).2.1,by have := (sound r (all r m)).2.2; scalar_tac⟩) (fun r m => stored r (all r m))
    exact ⟨ps,read,is ▸ perm.map _⟩
#print axioms rebases_right

/-- The bindings are written, and how. -/
theorem binds_runs {v : Slice Bind}
    (room : (MachoOpcodeBinds.stream v.val).size+8 ≤ Std.Usize.max) (sound : ∀ r ∈ v.val, r.seg.val ≤ 15 ∧ -15 ≤ r.dylib_ordinal.val) :
    ∃ w, encode_bind v = ok (.Ok w) ∧ (v.val = [] ∧ w.val = [] ∨ ∃ n, bytes w.val = MachoOpcodeBinds.stream v.val ++ MachoOpcodeRebase.zeros n) := by
  unfold encode_bind
  have test : core.slice.Slice.is_empty v = ok (decide (v.val = [])) := by simp [core.slice.Slice.is_empty,Slice.length,List.length_eq_zero_iff]
  rw [test]
  simp only [bind_ok,decide_eq_true_eq]
  split
  · rename_i none_
    exact ⟨_,rfl,.inl ⟨none_,rfl⟩⟩
  · obtain ⟨z,n,put,few,-,wrote⟩ := MachoOpcodeBinds.put_binds (out := alloc.vec.Vec.new Std.U8) (l := v) sound (by simpa using room)
    rw [put]
    exact ⟨z,by simp only [bind_ok,uncurry_apply_pair],.inr ⟨n,by simpa [bytes] using wrote⟩⟩

theorem binds_written {v : Slice Bind} {w : alloc.vec.Vec Std.U8} (run : encode_bind v = ok (.Ok w))
    (room : (MachoOpcodeBinds.stream v.val).size+8 ≤ Std.Usize.max) (sound : ∀ r ∈ v.val, r.seg.val ≤ 15 ∧ -15 ≤ r.dylib_ordinal.val) :
    v.val = [] ∧ w.val = [] ∨ ∃ n, bytes w.val = MachoOpcodeBinds.stream v.val ++ MachoOpcodeRebase.zeros n := by
  obtain ⟨z,ran,is⟩ := binds_runs room sound
  cases same (ran.symm.trans run); exact is

/-- **The table of bindings** has each row, in the order of the rows. -/
theorem binds_right {v : Slice Bind} {w : alloc.vec.Vec Std.U8} (run : encode_bind v = ok (.Ok w))
    (room : (MachoOpcodeBinds.stream v.val).size+8 ≤ Std.Usize.max)
    {b : ByteArray} {view : View} {t : MachoLink.Table} (held : At b t.offset (bytes w.val)) (size : t.size = w.val.length)
    (sound : ∀ r ∈ v.val, Sound view r) : MachoLink.Image.bindings b view .plain t = .ok (v.val.map (wanted view),[]) := by
  rcases binds_written run room (fun r m => ⟨(sound r m).few,by have := (sound r m).known; omega⟩) with ⟨none_,empty⟩ | ⟨n,wrote⟩
  · have bound := held.bound
    rw [empty] at size bound
    simp at size bound
    unfold MachoLink.Image.bindings
    simp [size,bound,none_,require,MachoLink.Image.bindFrom,Except.bind,Except.pure]
  · exact MachoOpcodeBindReads.binds_read (n := n) sound (wrote ▸ held)
      (by rw [size]; have := congrArg ByteArray.size wrote; simpa [MachoOpcodeRebase.zeros_size] using this)
#print axioms binds_right

/-- What is written for the weak bindings and the definitions that replace others: these sorted, each once. -/
theorem weak_written {v : alloc.vec.Vec WeakBind} {strong : Slice (Slice Std.U8)} {w : alloc.vec.Vec Std.U8} (run : encode_weak_bind v strong = ok (.Ok w))
    (room : ∀ l s, l.Perm v.val → (∀ x ∈ s, x ∈ strong.val.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max)
    (sound : ∀ r ∈ v.val, r.seg.val ≤ 15) :
    v.val = [] ∧ strong.val = [] ∧ w.val = [] ∨ ∃ l s n, l.Perm v.val ∧ (s.Pairwise fun x y => before y x = false) ∧
      (∀ x, x ∈ s ↔ ∃ y ∈ strong.val, y.val = x) ∧ bytes w.val = MachoOpcodeWeak.stream l s ++ MachoOpcodeRebase.zeros n := by
  unfold encode_weak_bind at run
  have empty_v : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by simp [alloc.vec.Vec.is_empty,List.length_eq_zero_iff]
  have empty_s : core.slice.Slice.is_empty strong = ok (decide (strong.val = [])) := by simp [core.slice.Slice.is_empty,Slice.length,List.length_eq_zero_iff]
  simp only [empty_v,empty_s,bind_ok,decide_eq_true_eq] at run
  split at run
  on_goal 1 => split at run
  on_goal 1 =>
    rename_i none_ none'
    cases same run
    exact .inl ⟨none_,none',rfl⟩
  all_goals
    obtain ⟨_,-,run⟩ := bound run
    obtain ⟨_,-,run⟩ := bound run
    obtain ⟨l,copy,run⟩ := bound run
    obtain ⟨l',copied,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec (Shared0T.Insts.CoreCloneClone (Slice Std.U8)) strong fun x _ => rfl)
    cases same (copied.symm.trans copy)
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut] at run
    obtain ⟨s,sort,run⟩ := bound run
    obtain ⟨d,dedup,run⟩ := bound run
    obtain ⟨o,sort',run⟩ := bound run
    obtain ⟨s',d',a,b,sorted,once,members⟩ := strong_right (v := strong) (l := l.slice) (by rw [← is])
    cases same (a.symm.trans sort)
    cases same (b.symm.trans dedup)
    obtain ⟨o',c,perm⟩ := weak_perm v.slice
    cases same (c.symm.trans sort')
    replace perm : o.val.Perm v.val := perm
    have listed (x : Text) : x ∈ d.val.map (·.val) ↔ ∃ y ∈ strong.val, y.val = x := by simp [members]
    have hl : (alloc.vec.Vec.deref (⟨o⟩ : alloc.vec.Vec WeakBind)).val = o.val := deref _
    obtain ⟨z,n,put,few,-,wrote⟩ := MachoOpcodeWeak.put_weak_binds (out := alloc.vec.Vec.with_capacity Std.U8 ‹Std.Usize›)
      (l := alloc.vec.Vec.deref ⟨o⟩) (strong := alloc.vec.Vec.deref d) (fun r m => sound r (perm.subset (by rwa [hl] at m))) (by
        rw [hl,deref,fresh]
        have := room o.val (d.val.map (·.val)) perm (fun x m => by simpa using (listed x).mp m) once
        simpa using this)
    rw [put] at run
    simp only [bind_ok,uncurry_apply_pair] at run
    cases same run
    rw [hl,deref,fresh] at wrote
    exact .inr ⟨_,_,n,perm,sorted,listed,by simpa [bytes] using wrote⟩

/-- **The table of weak bindings** has each row, and each definition that replaces others. -/
theorem weak_right {v : alloc.vec.Vec WeakBind} {strong : Slice (Slice Std.U8)} {w : alloc.vec.Vec Std.U8} (run : encode_weak_bind v strong = ok (.Ok w))
    (room : ∀ l s, l.Perm v.val → (∀ x ∈ s, x ∈ strong.val.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max)
    {b : ByteArray} {view : View} {t : MachoLink.Table} (held : At b t.offset (bytes w.val)) (size : t.size = w.val.length)
    (sound : ∀ r ∈ v.val, Weak view r) (clean : ∀ x ∈ strong.val, 0#u8 ∉ x.val) :
    ∃ ps names, MachoLink.Image.bindings b view .weak t = .ok (ps,names) ∧ ps.Perm (v.val.map (shared view)) ∧
      ∀ n, n ∈ names ↔ ∃ x ∈ strong.val, spell x.val = n := by
  rcases weak_written run room (fun r m => (sound r m).few) with ⟨none_,none',empty⟩ | ⟨l,s,n,perm,sorted,listed,wrote⟩
  · have bound := held.bound
    rw [empty] at size bound
    simp at size bound
    refine ⟨[],[],?_,by simp [none_],by simp [none']⟩
    unfold MachoLink.Image.bindings
    simp [size,bound,require,MachoLink.Image.bindFrom,Except.bind,Except.pure]
  · refine ⟨_,_,MachoOpcodeBindReads.weak_binds_read (n := n) (fun r m => sound r (perm.subset m)) (fun x m => ?_) sorted (wrote ▸ held)
      (by rw [size]; have := congrArg ByteArray.size wrote; simpa [MachoOpcodeRebase.zeros_size] using this),perm.map _,fun n => ?_⟩
    · obtain ⟨y,there,rfl⟩ := (listed x).mp m
      exact clean y there
    · simp [listed]
#print axioms weak_right
end MachoTableReads

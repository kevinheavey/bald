import DsoFirstDefinition
import FindMap
import ParseRun
import ParLaws
import LoopRounds
import Straight

/-! The index that Bald builds of the names of all libraries if a link has very many questions about them: it leads each name to the first library that has it. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
namespace bald_dso_first_definition
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Library (σ : Type) [Foreign σ] := bald_dynamic.SharedObject (σ := σ)
abbrev Leading (T : Type) := std.collections.hash.map.HashMap (Slice Std.U8) T
abbrev Names := Leading Std.U32

open Classical in
/-- The library that a map gives for a name. -/
noncomputable def look {T : Type} (m : Leading T) (key : Slice Std.U8) : Option T := (m.entries.find? fun e => key = e.1).map (·.2)

open Classical in
theorem same_text (q x : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = ok (decide (q = x)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have : (q.val.map UScalar.val = x.val.map UScalar.val) ↔ q = x :=
    ⟨fun h => Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
  by_cases h : q = x <;> simp [h,this]

open Classical in
/-- The first library with a name keeps it. -/
theorem add_key_ok {T : Type} (m : Leading T) (key : Slice Std.U8) (i : T) :
    ∃ m', add_key m key i = ok m' ∧ ∀ q, look m' q = (look m q).or (if q = key then some i else none) := by
  obtain ⟨e,back,entry,insert,then_⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec
    (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) m key i (same_text key)
  change e.or_insert i = ok ((look m key).getD i,back) at insert
  refine ⟨⟨(back ((look m key).getD i)).entries⟩,?_,fun q => ?_⟩
  · unfold add_key
    refine (Straight.pass entry _).trans ?_
    exact Straight.pass insert _
  · refine (then_ _ q).trans ?_
    change (if q = key then some ((look m key).getD i) else look m q) = _
    by_cases h : q = key
    · subst h
      cases look m q <;> simp
    · simp [h]

/-- The iterator that `keys` returns. -/
abbrev Walk (σ : Type) [Foreign σ] [Calls σ] := IteratorChain
  (IteratorFlatten (IteratorIntoIterOption (core.slice.iter.Iter (Slice Std.U8))) (core.iter.traits.collect.IntoIterator.Blanket (IteratorSliceIter (Slice Std.U8)))
    (IteratorSliceIter (Slice Std.U8)))
  (IteratorFlatten (IteratorIntoIterOption (core.iter.adapters.map.Map (bald_dso_definitions.Iter (σ := σ)) bald_dso_definitions.Definitions.keys.closure_2.closure))
    (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap
      bald_dso_definitions.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym
      bald_dso_definitions.Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8))
    (IteratorMap bald_dso_definitions.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym
      bald_dso_definitions.Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8))

/-- `names` says which names a walk over the keys of each library meets, in any order. -/
def Walks (names : Library σ → List (Slice Std.U8)) (u : Library σ) : Prop :=
  ∃ it ks, bald_dynamic.SharedObject.keys u = ok it ∧ (Walk σ).Yields it ks ∧ ∀ q, q ∈ ks ↔ q ∈ names u

open Classical in
theorem add_keys_ok {names : Library σ → List (Slice Std.U8)} {u : Library σ} (walks : Walks names u) (m : Names) (i : Std.U32) :
    ∃ m', add_keys m u i = ok m' ∧ ∀ q, look m' q = (look m q).or (if q ∈ names u then some i else none) := by
  obtain ⟨it,ks,start,yields,same⟩ := walks
  suffices all : ∀ m, ∃ m', add_keys_loop it m i = ok m' ∧ ∀ q, look m' q = (look m q).or (if q ∈ ks then some i else none) by
    obtain ⟨m',run,is⟩ := all m
    exact ⟨m',by unfold add_keys; exact (Straight.pass start _).trans run,fun q => by rw [is]; congr 1; exact if_congr (same q) rfl rfl⟩
  clear start same
  induction yields with
  | nil stop =>
    intro m
    refine ⟨m,?_,fun q => by simp⟩
    unfold add_keys_loop
    refine LoopRounds.last ?_
    unfold add_keys_loop.body
    exact (Straight.pass stop _).trans rfl
  | @cons s t x xs step _ ih =>
    intro m
    obtain ⟨m1,one,is1⟩ := add_key_ok m x i
    obtain ⟨m2,rest,is2⟩ := ih m1
    refine ⟨m2,?_,fun q => ?_⟩
    · unfold add_keys_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      unfold add_keys_loop.body
      exact (Straight.pass step _).trans ((Straight.pass one _).trans rfl)
    · rw [is2,is1,Option.or_assoc]
      congr 1
      by_cases h : q = x <;> by_cases k : q ∈ xs <;> simp [h,k]

/-- A place in the list as the map stores it. -/
def stored (n : Nat) : Std.U32 := ⟨BitVec.ofNat _ n⟩

/-- What one task does with its libraries. -/
abbrev fill (c : Std.Usize) (x : Std.Usize × Slice (Library σ)) : Result Names :=
  FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call c x

/-- `m` leads each name to the first of these libraries that has it. The first library has the number `base`. -/
def Leads (names : Library σ → List (Slice Std.U8)) (base : Nat) (us : List (Library σ)) (m : Names) : Prop :=
  ∀ q, look m q = (us.findIdx? fun u => decide (q ∈ names u)).map fun j => stored (base + j)

set_option linter.unusedSimpArgs false in
open Classical in
theorem fill_ok (empty : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8) Std.U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩)
    {names : Library σ → List (Slice Std.U8)} (c at_ : Std.Usize) (s : Slice (Library σ)) (walks : ∀ u ∈ s.val, Walks names u)
    (room : at_.val * c.val + s.val.length ≤ Std.Usize.max) : ∃ m, fill c (at_,s) = ok m ∧ Leads names (at_.val * c.val) s.val m := by
  suffices all : ∀ (us : List (Library σ)) (k : Std.Usize) (m : Names), s.val.drop k.val = us → k.val ≤ s.val.length → ∃ m',
      FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call_loop
        c ⟨⟨s,k.val⟩,k⟩ at_ m = ok m' ∧
      ∀ q, look m' q = (look m q).or ((us.findIdx? fun u => decide (q ∈ names u)).map fun j => stored (at_.val * c.val + k.val + j)) by
    obtain ⟨m,run,is⟩ := all s.val 0#usize ⟨[]⟩ (by simp) (Nat.zero_le _)
    refine ⟨m,?_,fun q => ?_⟩
    · show FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call c (at_,s) = _
      unfold FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call
      refine (Straight.pass empty _).trans ?_
      refine (Straight.pass (show core.slice.Slice.iter s = ok ⟨s,0⟩ from rfl) _).trans ?_
      exact (Straight.pass (x := (⟨⟨s,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Library σ)))) rfl _).trans run
    · rw [is q]; simp [look]
  intro us
  induction us with
  | nil =>
    intro k m over _
    refine ⟨m,?_,fun q => by simp⟩
    refine LoopRounds.last ?_
    unfold FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call_loop.body
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem s k.val over]
  | cons u us ih =>
    intro k m here_ low
    obtain ⟨next,rest,mem⟩ := LoopRounds.item s k.val u us here_
    have inside : k.val < s.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at here_; cases here_
    obtain ⟨k1,count,k1_⟩ := Straight.result (Std.Usize.add_spec (x := k) (y := 1#usize) (by simp; scalar_tac))
    have k1_ : k1.val = k.val + 1 := by simpa using k1_
    obtain ⟨p,mul1,mul2,p_⟩ := Straight.timesSize at_ c (by omega)
    obtain ⟨n,add1,add2,n_⟩ := Straight.plusSize p k (by omega)
    obtain ⟨m1,one,is1⟩ := add_keys_ok (walks u mem) m (UScalar.cast .U32 n)
    obtain ⟨m2,go,is2⟩ := ih k1 m1 (by rw [k1_]; exact rest) (by omega)
    have cast_ : (UScalar.cast .U32 n : Std.U32) = stored (at_.val * c.val + k.val) := by
      refine UScalar.eq_of_val_eq ?_
      rw [UScalar.cast_val_eq,n_,p_]
      show _ = (BitVec.ofNat 32 _).toNat
      rw [BitVec.toNat_ofNat]; rfl
    refine ⟨m2,?_,fun q => ?_⟩
    · rw [k1_] at go
      refine (LoopRounds.more ?_).trans go
      unfold FirstDefinitions.build.closure.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceShared7SharedObjectHashMapShared9SliceU8U32FxBuildHasherGlobal.call_loop.body
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,next,Std.bind_ok,count,uncurry,mul1,mul2,add1,add2,lift,one]
    · rw [is2,is1,Option.or_assoc,List.findIdx?_cons]
      congr 1
      by_cases h : q ∈ names u
      · simp [h,cast_]
      · simp only [h,decide_false,Bool.false_eq_true,ite_false,Option.none_or,Option.map_map]
        cases us.findIdx? fun u => decide (q ∈ names u) with
        | none => rfl
        | some j => simp only [Option.map_some,Function.comp]; rw [k1_]; congr 2; omega

private theorem passed {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

open Classical in
/-- The maps of all tasks, asked one after the other: each task has the next `n` libraries of the list. -/
theorem runs_ok (empty : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8) Std.U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩)
    {names : Library σ → List (Slice Std.U8)} (n : Std.Usize) (v : List (Library σ)) (walks : ∀ u ∈ v, Walks names u) (small : v.length ≤ Std.Usize.max) :
    ∀ (xs : List (Std.Usize × Slice (Library σ))) (i : Nat) (ms : List Names),
      (∀ (j : Nat) x, xs[j]? = some x → x.1.val = i+j ∧ x.2.val = (v.drop ((i+j)*n.val)).take n.val ∧ (i+j)*n.val ≤ v.length) →
      bald_par.each (fill n) xs = ok ms →
      ∀ q, ms.findSome? (look · q) = (((v.drop (i*n.val)).take (xs.length*n.val)).findIdx? fun u => decide (q ∈ names u)).map fun j => stored (i*n.val + j)
  | [], i, ms, _, ran => by
    cases ParseRun.same (show ok [] = ok ms from ran)
    intro q; simp
  | x :: xs, i, ms, places, ran => by
    obtain ⟨m,one,ran⟩ := passed ran
    obtain ⟨rest,go,ran⟩ := passed ran
    cases ParseRun.same ran
    obtain ⟨at_,part,low⟩ := places 0 x rfl
    rw [Nat.add_zero] at at_ part low
    have size : x.2.val.length ≤ v.length - i*n.val := by rw [part,List.length_take,List.length_drop]; omega
    obtain ⟨m',run,leads⟩ := fill_ok empty (names := names) n x.1 x.2 (fun u mem => walks u (by
      rw [part] at mem; exact List.mem_of_mem_drop (List.mem_of_mem_take mem))) (by rw [at_]; omega)
    cases ParseRun.same (one.symm.trans run)
    have later := runs_ok empty n v walks small xs (i+1) rest (fun j y h => by
      have := places (j+1) y h
      rwa [show i+(j+1) = i+1+j by omega] at this) go
    intro q
    have split_ : (v.drop (i*n.val)).take ((xs.length+1)*n.val) = x.2.val ++ (v.drop ((i+1)*n.val)).take (xs.length*n.val) := by
      rw [show (xs.length+1)*n.val = n.val + xs.length*n.val by rw [Nat.succ_mul]; omega,List.take_add,part,List.drop_drop,
        show i*n.val + n.val = (i+1)*n.val by rw [Nat.succ_mul]]
    rw [List.findSome?_cons,leads q,later q,List.length_cons,split_,List.findIdx?_append,at_]
    cases x.2.val.findIdx? fun u => decide (q ∈ names u) with
    | some j => rfl
    | none =>
      simp only [Option.map_none,Option.none_or]
      by_cases full : i*n.val + n.val ≤ v.length
      · have : x.2.val.length = n.val := by rw [part,List.length_take,List.length_drop]; omega
        rw [this,Option.map_map]
        congr 1; funext j
        show stored _ = stored _
        congr 1; dsimp only; rw [Nat.succ_mul]; omega
      · have : v.drop ((i+1)*n.val) = [] := List.drop_eq_nil_of_le (by rw [Nat.succ_mul]; omega)
        simp [this]

open Classical in
/-- What the index gives, whatever runs in parallel. -/
def Index (names : Library σ → List (Slice Std.U8)) (v : List (Library σ)) (ms : List Names) : Prop :=
  ∀ q, ms.findSome? (look · q) = (v.findIdx? fun u => decide (q ∈ names u)).map stored

/-- **The index leads each name to the first library that has it**, if Bald builds one. In any case it keeps the list of libraries. -/
theorem new_ok (empty : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8) Std.U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩)
    {names : Library σ → List (Slice Std.U8)} {par} {v : alloc.vec.Vec (Library σ)} {n : Std.Usize} {f} (walks : ∀ u ∈ v.val, Walks names u)
    (ran : FirstDefinitions.new par v n = ok f) : f.dsos = v ∧ ∀ ms, f.index = some ms → Index names v.val ms.val := by
  unfold FirstDefinitions.new at ran
  obtain ⟨size,_,ran⟩ := passed ran
  unfold FirstDefinitions.build at ran
  obtain ⟨index,built,ran⟩ := passed ran
  cases ParseRun.same ran
  refine ⟨rfl,fun ms is => ?_⟩
  dsimp only at is
  subst is
  cases size with
  | none => cases ParseRun.same (show ok none = _ from built)
  | some _ =>
    obtain ⟨ms',made,built⟩ := passed built
    cases ParseRun.same built
    replace made : FirstDefinitions.build.closure.Insts.CoreOpsFunctionFnOnceTupleVecHashMapShared1SliceU8U32FxBuildHasherGlobal.call_once (v,par) () = ok ms := made
    unfold FirstDefinitions.build.closure.Insts.CoreOpsFunctionFnOnceTupleVecHashMapShared1SliceU8U32FxBuildHasherGlobal.call_once at made
    obtain ⟨threads,_,made⟩ := passed made
    obtain ⟨few,_,made⟩ := passed made
    obtain ⟨run,_,made⟩ := passed made
    obtain ⟨c,cut,made⟩ := passed made
    have pos : 0 < run.val := by
      by_contra zero
      unfold bald_par.Par.chunks at cut
      rw [ite_eq_left (by omega)] at cut
      exact absurd cut (by simp)
    cases ParseRun.same ((ParLaws.chunks_ok par (alloc.vec.Vec.deref v) pos).symm.trans cut)
    obtain ⟨e,numbers,made⟩ := passed made
    cases ParseRun.same (show ok _ = ok e from numbers)
    obtain ⟨m,mapped,made⟩ := passed made
    cases ParseRun.same (show ok _ = ok m from mapped)
    have whole : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    have small : v.val.length ≤ Std.Usize.max := v.property
    have many := ParLaws.pieces_length run.val (alloc.vec.Vec.deref v)
    rw [whole] at many
    have most : (v.val.length + run.val - 1) / run.val ≤ v.val.length := by
      have := Nat.le_mul_of_pos_right v.val.length pos
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.succ_mul]; omega))
    obtain ⟨xs,numbered,items,places⟩ := ParLaws.numbered_ok (bald_par.pieces run.val (alloc.vec.Vec.deref v)) 0 (by omega)
    have each := ParLaws.collect_map (ParLaws.gives_enumerate (ParLaws.gives_chunks par (alloc.vec.Vec.deref v) run) numbered) _ run made
    have length : xs.length = (v.val.length + run.val - 1) / run.val := by rw [← many,← items,List.length_map]
    have reach : v.val.length ≤ xs.length * run.val := by
      rw [length]
      have whole := Nat.div_add_mod (v.val.length + run.val - 1) run.val
      have part := Nat.mod_lt (v.val.length + run.val - 1) pos
      rw [Nat.mul_comm] at whole; omega
    intro q
    have all := runs_ok empty run v.val walks small xs 0 ms.val (fun j x at_ => by
      obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp at_
      have one : x.1.val = j := by
        have := congrArg (·[j]?) places
        have := this; simp [inside,is] at this; omega
      have two : x.2 = (bald_par.pieces run.val (alloc.vec.Vec.deref v))[j]'(by rw [many,← length]; exact inside) := by
        have := congrArg (·[j]?) items
        simp only [List.getElem?_map,at_,Option.map_some] at this
        exact (List.getElem?_eq_some_iff.mp this.symm).2.symm
      refine ⟨by omega,?_,?_⟩
      · rw [two,ParLaws.pieces_get,whole,Nat.zero_add]
      · have : (j+1)*run.val ≤ v.val.length + run.val - 1 := (Nat.le_div_iff_mul_le pos).mp (by rw [← length]; exact inside)
        rw [Nat.succ_mul] at this
        rw [Nat.zero_add]; omega) each q
    rw [all,Nat.zero_mul,List.drop_zero,List.take_of_length_le reach]
    congr 1; funext j; rw [Nat.zero_add]

/-- Asking the maps in order. -/
theorem key_ok (ms : Slice Names) (q : Slice Std.U8) : FirstDefinitions.key ms q = ok ((ms.val.findSome? (look · q)).map (UScalar.cast .Usize)) := by
  classical
  have get (m : Names) : std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m q =
      ok (look m q) := by
    rw [std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) (same_text q)]; rfl
  obtain ⟨j,run⟩ := FindMap.on (IteratorSliceIter Names)
    FirstDefinitions.key.closure.Insts.CoreOpsFunctionFnMutTupleShared3HashMapShared4SliceU8U32FxBuildHasherGlobalOptionShared5U32 q (look · q)
    (IteratorStream.slice ms) fun m _ => by
      show FirstDefinitions.key.closure.Insts.CoreOpsFunctionFnMutTupleShared3HashMapShared4SliceU8U32FxBuildHasherGlobalOptionShared5U32.call_mut q m = _
      unfold FirstDefinitions.key.closure.Insts.CoreOpsFunctionFnMutTupleShared3HashMapShared4SliceU8U32FxBuildHasherGlobalOptionShared5U32.call_mut
      exact (Straight.pass (get m) _).trans rfl
  unfold FirstDefinitions.key
  refine (Straight.pass (show core.slice.Slice.iter ms = ok ⟨ms,0⟩ from rfl) _).trans ((Straight.pass run _).trans ?_)
  cases ms.val.findSome? (look · q) <;> simp [core.option.Option.map,
    FirstDefinitions.key.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3U32Usize.call_once]

/-- Bald builds no index for fewer than 2^21 questions, one for each name and library. -/
theorem small_new (par) (v : alloc.vec.Vec (Library σ)) (n : Std.Usize) (small : n.val * v.val.length < 2^21) :
    FirstDefinitions.new par v n = ok ⟨v,none⟩ := by
  have wide : 21 < UScalarTy.Usize.numBits := by
    show 21 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have least : ∃ i, MIN_PROBES = ok i ∧ i.val = 2^21 := by
    unfold MIN_PROBES
    refine ⟨_,Straight.shl 1#usize 21#i32 ⟨by decide,wide⟩,?_⟩
    show ((1#usize : Std.Usize).bv <<< 21).toNat = 2^21
    rw [BitVec.toNat_shiftLeft,show (1#usize : Std.Usize).bv.toNat = 1 from by simp,Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) wide)
  obtain ⟨i,least,is⟩ := least
  have few : Std.Usize.saturating_mul n (Slice.len (alloc.vec.Vec.deref v)) < i := by
    show (Std.Usize.saturating_mul n (Slice.len (alloc.vec.Vec.deref v))).val < i.val
    have cap : (Std.Usize.saturating_mul n (Slice.len (alloc.vec.Vec.deref v))).val ≤ n.val * (Slice.len (alloc.vec.Vec.deref v)).val := by
      show (UScalar.saturating_mul n (Slice.len (alloc.vec.Vec.deref v))).val ≤ _
      rw [UScalar.saturating_mul_val_eq]; exact Nat.min_le_right _ _
    rw [show (Slice.len (alloc.vec.Vec.deref v)).val = v.val.length by simp [alloc.vec.Vec.deref]] at cap
    omega
  have smallSize : FirstDefinitions.index_size par (alloc.vec.Vec.deref v) n = ok none := by
    unfold FirstDefinitions.index_size
    refine (Straight.pass (x := Std.Usize.saturating_mul n (Slice.len (alloc.vec.Vec.deref v))) rfl _).trans ((Straight.pass least _).trans ?_)
    rw [ite_eq_left few]
  unfold FirstDefinitions.new
  refine (Straight.pass smallSize _).trans ?_
  unfold FirstDefinitions.build
  exact (Straight.pass (x := none) rfl _).trans rfl

#print axioms add_key_ok
#print axioms small_new
#print axioms new_ok
#print axioms key_ok
#print axioms add_keys_ok
#print axioms fill_ok
end bald_dso_first_definition

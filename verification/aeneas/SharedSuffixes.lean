import LayoutDynGnuOrder
import LoopRounds
import PartialLoop
import MarkPeel

/-! Which names of dynamic symbols are ends of others, for a table with few symbols (`share`). Each such name gets an owner that keeps its own bytes,
and where in the owner's name it starts. The order of the names decides which are found, but not whether the answer is right. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_gnu_order
open bald_layout_types (DynStringOffset)
open PartialLoop (Gives)
namespace SharedSuffixes
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev at_ (o : DynStringOffset) : Nat := UScalar.val (ty := .U32) o

/-- Where name `i` ends in a table with `len` bytes: at the next one, or at the end. -/
def stop (offsets : List DynStringOffset) (len i : Nat) : Nat := (offsets[i+1]?.map at_).getD len

/-- The bytes of name `i`, with its NUL. -/
def text (bytes : List Std.U8) (offsets : List DynStringOffset) (i : Nat) : List Std.U8 :=
  match offsets[i]? with
  | some o => (bytes.take (stop offsets bytes.length i)).drop (at_ o)
  | none => []

abbrev bit (w : Std.U64) (i : Nat) : Prop := w.bv.getLsbD i = true

theorem index_ (o : DynStringOffset) : ∃ i : Std.Usize, DynStringOffset.index o = ok i ∧ i.val = at_ o := by
  refine ⟨UScalar.cast .Usize (show Std.U32 from o),rfl,?_⟩
  simp

theorem got {T : Type} {s : Slice T} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl : y = x := by simpa using ran
    simpa using eq

theorem got' {T : Type} {n : Std.Usize} {s : Array T n} {i : Std.Usize} : Gives (Array.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Array.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl : y = x := by simpa using ran
    simpa using eq

theorem put {T : Type} {s : Slice T} {i : Std.Usize} {x : T} : Gives (Slice.update s i x) fun r => i.val < s.val.length ∧ r.val = s.val.set i.val x := by
  intro r ran
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl := (show _ = r by simpa using ran)
    exact ⟨(List.getElem?_eq_some_iff.mp eq).1,Slice.from_val _ _⟩

theorem put' {T : Type} {n : Std.Usize} {s : Array T n} {i : Std.Usize} {x : T} :
    Gives (Array.update s i x) fun r => i.val < s.val.length ∧ r.val = s.val.set i.val x := by
  intro r ran
  unfold Array.update at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl := (show _ = r by simpa using ran)
    exact ⟨(List.getElem?_eq_some_iff.mp (by simpa using eq)).1,Array.from_val _ _⟩

theorem end_is (offsets : Slice DynStringOffset) (i len : Std.Usize) (small : i.val + 1 ≤ Std.Usize.max) :
    ∃ e, suffixes.end offsets i len = ok e ∧ e.val = stop offsets.val len.val i.val := by
  obtain ⟨j,run,wrap,j_⟩ := Straight.plusSize i 1#usize (by simpa using small)
  have j_ : j.val = i.val + 1 := by simpa using j_
  unfold suffixes.end stop
  simp only [run,wrap,lift,bind_ok,bind_tc_ok]
  rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice DynStringOffset) offsets j = ok offsets.val[j.val]? from rfl]
  simp only [bind_ok,bind_tc_ok,j_]
  cases offsets.val[i.val+1]? with
  | none => exact ⟨len,rfl,rfl⟩
  | some o => obtain ⟨e,run,e_⟩ := index_ o; exact ⟨e,run,e_⟩

theorem range_is {T : Type} (s : Slice T) (a b : Std.Usize) :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a,b⟩) fun r =>
      a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ r.val = (s.val.take b.val).drop a.val := by
  intro r ran
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = _ at ran
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at ran
  split at ran
  · rename_i h
    obtain rfl := (show _ = r by simpa using ran)
    refine ⟨by simpa using h.1,by simpa using h.2,?_⟩
    rw [Slice.from_val]
    simp [List.slice,List.drop_take]
  · simp at ran

/-- `name` gives the bytes of the name. -/
theorem named (bytes : Slice Std.U8) (offsets : Slice DynStringOffset) (id : Std.U8) :
    Gives (suffixes.name (bytes,offsets) id) fun s => id.val < offsets.val.length ∧ s.val = text bytes.val offsets.val id.val := by
  unfold suffixes.name
  simp only [lift,bind_ok,bind_tc_ok]
  have id_ : (UScalar.cast .Usize id : Std.Usize).val = id.val := by simp
  refine Gives.step fun o o_ => ?_
  have o_ := got o o_
  rw [id_] at o_
  obtain ⟨a,run,a_⟩ := index_ o
  obtain ⟨e,run',e_⟩ := end_is offsets (UScalar.cast .Usize id) (Slice.len bytes) (by rw [id_]; scalar_tac)
  simp only [run,run',bind_ok,bind_tc_ok]
  refine Gives.imp (range_is bytes a e) fun s is => ⟨(List.getElem?_eq_some_iff.mp o_).1,?_⟩
  rw [is.2.2,a_,e_,id_]
  simp [text,o_]

/-- One bit of a word. -/
theorem one_bit {n : Nat} (small : n < 64) {w z : Std.U64} (z_ : z.bv = 1#64 <<< n) (i : Nat) : bit (w ||| z) i ↔ bit w i ∨ i = n := by
  show (w.bv ||| z.bv).getLsbD i = true ↔ _
  rw [z_]
  simp only [BitVec.getLsbD_or,Bool.or_eq_true]
  refine or_congr Iff.rfl ?_
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    simp at b
    omega
  · rintro rfl
    simp [small]

/-- What `share` says about name `i`: its owner, which keeps its own bytes, ends with it. -/
structure Owned (bytes : List Std.U8) (offsets : List DynStringOffset) (own : Nat → Prop) (owner : List Std.U8) (skip : List Std.U32) (i : Nat) : Prop where
  inside : i < offsets.length
  whose : ∃ k s, owner[i]? = some k ∧ skip[i]? = some s ∧ k.val < offsets.length ∧ own k.val ∧ s.val ≤ (text bytes offsets k.val).length ∧
    text bytes offsets i = (text bytes offsets k.val).drop s.val

theorem ends (s needle : Slice Std.U8) :
    Gives (core.slice.Slice.ends_with core.cmp.PartialEqU8 s needle) fun b => b = true →
      needle.val.length ≤ s.val.length ∧ needle.val = s.val.drop (s.val.length - needle.val.length) := by
  intro b ran yes
  subst yes
  unfold core.slice.Slice.ends_with at ran
  split at ran
  · rename_i le
    rw [core.slice.cmp.PartialEqSlice.eq_u8] at ran
    refine ⟨by simpa using le,?_⟩
    have same : needle.val.map UScalar.val = (s.val.drop (s.val.length - needle.val.length)).map UScalar.val := by
      simpa [Slice.eq_iff,Slice.from_val,List.map_drop] using ran
    exact List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) same
  · simp at ran

theorem share_is (bytes : Slice Std.U8) (offsets : Slice DynStringOffset) (order : Slice Std.U8) (owner : Array Std.U8 64#usize) (skip : Array Std.U32 64#usize)
    (few : offsets.val.length ≤ 64) (small : bytes.val.length < 2^32) (once : order.val.Nodup) :
    Gives (suffixes.share (bytes,offsets) order owner skip) fun r =>
      ∀ i, bit r.1 i → Owned bytes.val offsets.val (¬ bit r.1 ·) r.2.1.val r.2.2.val i := by
  unfold suffixes.share
  refine Gives.step fun last last_ => Gives.step fun s2 rest_ => Gives.step fun iter start => ?_
  have last_ := got last last_
  have rest_ : s2.val = order.val.drop 1 := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _ at rest_
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at rest_
    split at rest_
    · obtain rfl := (show _ = s2 by simpa using rest_)
      simp [Slice.from_val]
    · simp at rest_
  obtain rfl : iter = ⟨s2,0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using start.symm
  have split_ : order.val = last :: s2.val := by
    rw [rest_]
    cases h : order.val with
    | nil => simp [h] at last_
    | cons x xs => simp [h] at last_; simp [last_]
  unfold suffixes.share_loop
  refine Gives.loops (inv := fun (iter,owner,skip,shared,last) =>
    let rest := iter.slice.val.drop iter.i
    (last :: rest).Nodup ∧ (∀ x ∈ last :: rest, ¬ bit shared x.val) ∧
      ∀ i, bit shared i → Owned bytes.val offsets.val (fun k => ¬ bit shared k ∧ ∀ x ∈ rest, k ≠ x.val) owner.val skip.val i) ?_
    ⟨by simpa [split_] using once,by simp [bit],by simp [bit]⟩
  intro ⟨iter,owner,skip,shared,last⟩ ⟨once,free,owned⟩
  unfold suffixes.share_loop.body
  obtain ⟨s,at_⟩ := iter
  cases rest : s.val.drop at_ with
  | nil =>
    simp only [LoopRounds.noItem s at_ rest,bind_ok,bind_tc_ok]
    refine Gives.ret fun i on => ?_
    obtain ⟨inside,k,s,a,b,c,d,e⟩ := owned i on
    exact ⟨inside,k,s,a,b,c,d.1,e⟩
  | cons x xs =>
    obtain ⟨next,tail,_⟩ := LoopRounds.item s at_ x xs rest
    simp only [rest] at once free owned
    simp only [next,bind_ok,bind_tc_ok]
    refine Gives.step fun t t_ => Gives.step fun full full_ => Gives.step fun b b_ => ?_
    obtain ⟨x_in,t_⟩ := named bytes offsets x t t_
    obtain ⟨last_in,full_⟩ := named bytes offsets last full full_
    have b_ := ends full t b b_
    have once' := List.nodup_cons.mp once
    have once'' := List.nodup_cons.mp once'.2
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine Gives.ret ?_
      dsimp only
      rw [tail]
      refine ⟨once'.2,fun y m => free y (List.mem_cons_of_mem _ m),fun i on => ?_⟩
      obtain ⟨inside,k,s,a,b,c,d,e⟩ := owned i on
      exact ⟨inside,k,s,a,b,c,⟨d.1,fun y m => d.2 y (List.mem_cons_of_mem _ m)⟩,e⟩
    | true =>
      obtain ⟨le,suffix⟩ := b_ rfl
      have x_ : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
      have x' : (UScalar.cast .U32 x : Std.U32).val = x.val := by simp
      have x_small : x.val < 64 := by omega
      simp only [ite_true,lift,bind_ok,bind_tc_ok]
      refine Gives.step fun owner1 o1 => ?_
      obtain ⟨d,run,wrap,d_⟩ := Straight.minusSize (Slice.len full) (Slice.len t) (by simpa using le)
      have d_ : d.val = full.val.length - t.val.length := by simpa using d_
      simp only [run,wrap,bind_ok,bind_tc_ok]
      refine Gives.step fun skip1 s1 => ?_
      obtain ⟨_,o1⟩ := put' owner1 o1
      obtain ⟨_,s1⟩ := put' skip1 s1
      rw [x_] at o1 s1
      have cut : (UScalar.cast .U32 d : Std.U32).val = full.val.length - t.val.length := by
        have : full.val.length ≤ bytes.val.length := by
          rw [full_]; unfold text; split <;> simp
        rw [UScalar.cast_val_eq,d_]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      have round : ∀ z : Std.U64, z.bv = 1#64 <<< x.val →
          (let rest := s.val.drop (at_+1)
          (last :: rest).Nodup ∧ (∀ y ∈ last :: rest, ¬ bit (shared ||| z) y.val) ∧
            ∀ i, bit (shared ||| z) i → Owned bytes.val offsets.val (fun k => ¬ bit (shared ||| z) k ∧ ∀ y ∈ rest, k ≠ y.val) owner1.val skip1.val i) := by
        intro z z_
        have on := one_bit x_small (w := shared) z_
        have apart : ∀ {y}, y ∈ last :: xs → y.val ≠ x.val := by
          intro y m same
          have same : y = x := UScalar.eq_of_val_eq same
          subst same
          rcases List.mem_cons.mp m with rfl | m
          · exact once'.1 List.mem_cons_self
          · exact once''.1 m
        dsimp only
        rw [tail]
        have off : ∀ y ∈ last :: xs, ¬ bit (shared ||| z) y.val := by
          intro y m
          rw [on]
          rintro (h | h)
          · exact free y (by rcases List.mem_cons.mp m with rfl | m; exacts [List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)]) h
          · exact apart m h
        refine ⟨List.nodup_cons.mpr ⟨fun m => once'.1 (List.mem_cons_of_mem _ m),once''.2⟩,off,fun i set_ => ?_⟩
        by_cases same : i = x.val
        · subst same
          refine ⟨x_in,last,UScalar.cast .U32 d,?_,?_,last_in,⟨off last List.mem_cons_self,?_⟩,?_,?_⟩
          · rw [o1]; exact List.getElem?_set_self (by simp; omega)
          · rw [s1]; exact List.getElem?_set_self (by simp; omega)
          · intro y m eq
            have : last = y := UScalar.eq_of_val_eq eq
            exact once'.1 (List.mem_cons_of_mem _ (this ▸ m))
          · rw [cut,← full_]; omega
          · rw [cut,← full_,← t_]; exact suffix
        · obtain ⟨inside,k,s',a,b,c,d,e⟩ := owned i (((on i).mp set_).resolve_right same)
          refine ⟨inside,k,s',?_,?_,c,⟨?_,fun y m => d.2 y (List.mem_cons_of_mem _ m)⟩,e⟩
          · rw [o1,List.getElem?_set_ne (Ne.symm same)]; exact a
          · rw [s1,List.getElem?_set_ne (Ne.symm same)]; exact b
          · rw [on]
            rintro (h | h)
            · exact d.1 h
            · exact d.2 x List.mem_cons_self h
      first
      | refine Gives.step fun z shifted => Gives.ret (round z ?_)
        have : (1#u64 <<< x : Result Std.U64) = ok ⟨1#64 <<< x.val⟩ := by
          change UScalar.shiftLeft 1#u64 x.val = _
          simp only [UScalar.shiftLeft,show x.val < UScalarTy.U64.numBits from x_small,ite_true]
          rfl
        rw [this] at shifted
        exact (congrArg UScalar.bv (by simpa using shifted : (⟨1#64 <<< x.val⟩ : Std.U64) = z)).symm
      | refine Gives.ret (round _ ?_)
        rw [Straight.shlU64By _ _ (by rw [x']; exact x_small),x']
        rfl

#print axioms named
#print axioms share_is
end SharedSuffixes

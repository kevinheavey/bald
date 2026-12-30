import PeExtractScan
import PartialLoop

/-! The names that Bald's walk for GNU ld has met: which ones have a definition, and which ones something asked for. Each function is
read backwards: if it returns, it did what the theorem says. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bits of a name. Names beyond the table have none. -/
def bits (v : List Std.U8) (id : Nat) : Nat := ((v[id]?).map (·.val)).getD 0

theorem bind_ok {α β : Type} {m : Result α} {k : α → Result β} {r : β} :
    (Aeneas.Std.bind m k = ok r) ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m with
  | ret x => rw [Std.bind_ok]; simp
  | vis i c => rw [Std.bind_vis]; simp
  | div => rw [Std.bind_div]; simp

theorem same {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem index_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y at_
    cases same h
    exact at_

theorem index_mut_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.Usize.index_mut,Slice.index_mut_usize] at h
  obtain ⟨⟨y,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨z,at_,got⟩ := bind_ok.mp got
  cases same got
  cases same h
  refine ⟨?_,fun w => Slice.set_val_eq ..⟩
  simp only [Slice.index_usize] at at_
  split at at_
  · simp at at_
  · rename_i seen; cases same at_; exact seen

theorem is_defined_ok {s : bald_archive_extract.IdState} {id : Std.Usize} {b : Bool}
    (h : bald_archive_extract.IdState.is_defined s id = ok b) : b = decide (bits s.bits.val id.val &&& 1 ≠ 0) := by
  simp only [bald_archive_extract.IdState.is_defined,core.slice.Slice.get,core.slice.index.Usize.get,core.option.Option.is_some_and,
    bald_archive_extract.IdState.is_defined.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,alloc.vec.Vec.deref] at h
  unfold bits
  cases at_ : s.bits.val[id.val]? with
  | none => simp_all
  | some x =>
    simp [at_,bald_archive_extract.DEFINED] at h
    obtain ⟨i,one,h⟩ := bind_ok.mp h
    simp only [core.ops.bit.BitAndSharedU8.bitand] at one
    cases same one
    cases same h
    have zero : ∀ y : Std.U8, (y != 0#u8) = decide (y.val ≠ 0) := fun y => by
      by_cases h : y = 0#u8
      · subst h; rfl
      · have : y.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
        simp [h,this]
    rw [zero]
    simp [UScalar.val_and]

/-- The bit is set in place. -/
theorem set_bit {BIT : Std.U8} {v w : alloc.vec.Vec Std.U8} {id : Std.Usize} {r : core.result.Result Bool anyhow.Error}
    (h : (do
      let previous ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v id
      let (i1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v id
      let i2 ← lift (i1 ||| BIT)
      let i3 ← lift (previous &&& BIT)
      ok (core.result.Result.Ok (decide (i3 = 0#u8)), index_mut_back i2)) = ok (r, w)) :
    (bits w.val id.val = bits v.val id.val ||| BIT.val ∧ ∀ a, a ≠ id.val → bits w.val a = bits v.val a) ∧
      r = .Ok (decide (bits v.val id.val &&& BIT.val = 0)) := by
  obtain ⟨p,was,h⟩ := bind_ok.mp h
  have was := index_vec was
  obtain ⟨⟨x,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨at_,put_⟩ := index_mut_vec got
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  have small := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨⟨?_,fun a ne => ?_⟩,?_⟩
  · simp only [bits,put_,at_,List.getElem?_set_self small,Option.map_some,Option.getD_some]
    exact UScalar.val_or ..
  · simp [bits,put_,List.getElem?_set_ne (Ne.symm ne)]
  · simp only [bits,was,Option.map_some,Option.getD_some]
    congr 1
    refine decide_eq_decide.mpr ⟨fun e => ?_,fun e => UScalar.eq_of_val_eq ?_⟩
    · have := congrArg UScalar.val e; simpa [UScalar.val_and] using this
    · simpa [UScalar.val_and] using e

/-- A table that grows has no bits for the new names. -/
theorem grown_bits (l : List Std.U8) {n : Nat} (more : l.length ≤ n) (a : Nat) : bits (l.resize n 0#u8) a = bits l a := by
  have : l.resize n 0#u8 = l ++ List.replicate (n-l.length) 0#u8 := by simp [List.resize,List.take_of_length_le more]
  unfold bits
  rw [this,List.getElem?_append]
  split
  · rfl
  · rename_i out
    rw [List.getElem?_eq_none (by omega : l.length ≤ a),List.getElem?_replicate]
    split <;> rfl

theorem mark_ok {BIT : Std.U8} {v w : alloc.vec.Vec Std.U8} {id : Std.Usize} {b : Bool}
    (h : bald_archive_extract.mark BIT v id = ok (.Ok b,w)) :
    (bits w.val id.val = bits v.val id.val ||| BIT.val ∧ ∀ a, a ≠ id.val → bits w.val a = bits v.val a) ∧
      b = decide (bits v.val id.val &&& BIT.val = 0) := by
  unfold bald_archive_extract.mark at h
  simp only [core.option.Option.Insts.AnyhowContextTNever.context,alloc.vec.Vec.try_reserve] at h
  split at h
  · rename_i long
    obtain ⟨o,add,h⟩ := bind_ok.mp h
    cases same add
    cases sum : Usize.checked_add id 1#usize with
    | none => simp [sum,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | some val =>
      simp only [sum,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_ok] at h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,go,h⟩ := bind_ok.mp h
      cases same go
      obtain ⟨grown,resize,h⟩ := bind_ok.mp h
      have is : grown.val = v.val.resize val 0#u8 := by
        unfold alloc.vec.Vec.resize at resize
        split at resize
        · cases same resize; simp
        · obtain ⟨_,c,resize⟩ := bind_ok.mp resize
          cases same c; cases same resize; simp
      have more : v.val.length ≤ val.val := by
        have : val.val = id.val + 1 := by
          have := Usize.checked_add_bv_spec id 1#usize
          rw [sum] at this; simpa using this.2.1
        have : v.val.length ≤ id.val := by simpa using long
        omega
      obtain ⟨⟨one,others⟩,new⟩ := set_bit h
      rw [is] at one others new
      rw [grown_bits _ more] at one new
      cases new
      exact ⟨⟨one,fun a ne => by rw [others a ne,grown_bits _ more]⟩,rfl⟩
  · obtain ⟨sets,new⟩ := set_bit h
    cases new
    exact ⟨sets,rfl⟩

/-- Numbers as plain ones. -/
def names (l : List Std.Usize) : List Nat := l.map (·.val)

/-- An iterator that gives the names `rest it`, one after the other. -/
def Gives {I : Type} (next : I → Result (Option Std.Usize × I)) (rest : I → List Nat) : Prop :=
  ∀ it o it', next it = ok (o,it') → match o with
    | none => rest it = []
    | some id => rest it = id.val :: rest it'

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem gives_slice {T : Type} (f : T → Nat) {it it' : core.slice.iter.Iter T} {o : Option T} (h : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    match o with
    | none => (it.slice.val.drop it.i).map f = []
    | some x => (it.slice.val.drop it.i).map f = f x :: (it'.slice.val.drop it'.i).map f := by
  obtain ⟨slice,none_,some_⟩ := PartialLoop.next_element _ h
  cases o with
  | none => simp [List.drop_of_length_le (none_ rfl).1]
  | some x =>
    obtain ⟨at_,step⟩ := some_ x rfl
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    dsimp only at slice step ⊢
    rw [List.drop_eq_getElem_cons lt,is,slice,step]
    rfl

/-- What is left of a copied slice. -/
def left (c : core.iter.adapters.copied.Copied (core.slice.iter.Iter Std.Usize)) : List Nat := names (c.it.slice.val.drop c.it.i)

theorem gives_copied : Gives (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
    core.marker.CopyUsize).next left := by
  intro it o it' h
  obtain ⟨⟨o1,i⟩,next,h⟩ := bind_ok.mp h
  cases same h
  have := gives_slice (·.val) next
  cases o <;> exact this

/-- After `ids` are defined, their first bit is set, and no other bit has changed. -/
def Marked (v w : List Std.U8) (ids : List Nat) : Prop := ∀ a,
  decide (bits w a &&& 1 ≠ 0) = (decide (a ∈ ids) || decide (bits v a &&& 1 ≠ 0)) ∧
  decide (bits w a &&& 2 ≠ 0) = decide (bits v a &&& 2 ≠ 0)

theorem Marked.nil (v : List Std.U8) : Marked v v [] := fun a => by simp

theorem Marked.snoc {u v w : List Std.U8} {ids : List Nat} {id : Nat} (h : Marked u v ids) (here : bits w id = bits v id ||| 1)
    (others : ∀ a, a ≠ id → bits w a = bits v a) : Marked u w (ids ++ [id]) := by
  intro a
  obtain ⟨one,two⟩ := h a
  by_cases e : a = id
  · subst e
    rw [here,Nat.and_or_distrib_right,Nat.and_or_distrib_right,show (1 : Nat) &&& 2 = 0 from rfl,Nat.or_zero]
    refine ⟨?_,two⟩
    simp
  · rw [others a e,one,two]
    simp only [List.mem_append,List.mem_singleton,e,or_false]
    trivial

theorem definitions_ok {T0 I : Type} {inst : core.iter.traits.collect.IntoIterator T0 Std.Usize I} {rest : I → List Nat}
    (gives : Gives inst.iteratorInst.next rest) {it : I} {s t : bald_archive_extract.IdState} {u}
    (h : bald_archive_extract.IdState.add_definitions_loop inst it s = ok (.Ok u,t)) : Marked s.bits.val t.bits.val (rest it) := by
  unfold bald_archive_extract.IdState.add_definitions_loop at h
  refine PartialLoop.returns_any
    (fun x : I × bald_archive_extract.IdState => ∃ seen, rest it = seen ++ rest x.1 ∧ Marked s.bits.val x.2.bits.val seen)
    (fun r : core.result.Result Unit anyhow.Error × bald_archive_extract.IdState => ∀ u, r.1 = .Ok u → Marked s.bits.val r.2.bits.val (rest it))
    ?_ ⟨[],by simp,.nil _⟩ h u rfl
  rintro ⟨i,st⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one all sofar
  unfold bald_archive_extract.IdState.add_definitions_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives _ _ _ next
  cases o with
  | none =>
    cases same one
    intro u _
    rw [all,show rest i = [] from given,List.append_nil]
    exact sofar
  | some id =>
    obtain ⟨⟨r1,v⟩,marked,one⟩ := bind_ok.mp one
    cases r1 with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at b
      obtain ⟨_,_,b⟩ := bind_ok.mp b
      cases same b
      intro u bad; cases bad
    | Ok b1 =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      obtain ⟨⟨here,others⟩,_⟩ := mark_ok marked
      exact ⟨seen ++ [id.val],by rw [all,show rest i = id.val :: rest i' from given]; simp,sofar.snoc here others⟩

theorem Marked.trans {u v w : List Std.U8} {a b : List Nat} (h : Marked u v a) (k : Marked v w b) : Marked u w (a ++ b) := fun id => by
  rw [(k id).1,(k id).2,(h id).1,(h id).2]
  simp only [List.mem_append,Bool.decide_or]
  exact ⟨by cases decide (id ∈ a) <;> cases decide (id ∈ b) <;> simp,by trivial⟩


/-- **`IdState::reference`** sets the second bit, and says whether it was new. -/
theorem reference_ok {s t : bald_archive_extract.IdState} {id : Std.Usize} {b : Bool} (h : bald_archive_extract.IdState.reference s id = ok (.Ok b,t)) :
    b = decide (bits s.bits.val id.val &&& 2 = 0) ∧ ∀ a, decide (bits t.bits.val a &&& 1 ≠ 0) = decide (bits s.bits.val a &&& 1 ≠ 0) ∧
      decide (bits t.bits.val a &&& 2 ≠ 0) = (decide (a = id.val) || decide (bits s.bits.val a &&& 2 ≠ 0)) := by
  obtain ⟨⟨r,v⟩,marked,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨⟨here,others⟩,new⟩ := mark_ok marked
  refine ⟨new,fun a => ?_⟩
  by_cases e : a = id.val
  · subst e
    dsimp only
    rw [here,Nat.and_or_distrib_right,Nat.and_or_distrib_right,show UScalar.val 2#u8 &&& 1 = 0 from rfl,show UScalar.val 2#u8 &&& 2 = 2 from rfl,Nat.or_zero]
    refine ⟨rfl,?_⟩
    simp
  · dsimp only
    rw [others a e]
    simp [e]

end PeScanRust

import PartialLoop
import FrameHeader

/-! A `.eh_frame_hdr` that `write` says it has written has all its addresses in reach. -/
open Aeneas Aeneas.Std Result ControlFlow bald_par bald_eh_frame_hdr
open PartialLoop (Gives bound)
open FrameHeader
namespace FrameHeaderReach
set_option linter.unusedSimpArgs false

/-- `word` gives a value only for a distance in reach. -/
theorem near_word {x base : Std.U64} {v : Std.U32} (h : word false (core.num.U64.wrapping_sub x base) = ok (some v)) : Near x base := by
  unfold Near
  generalize core.num.U64.wrapping_sub x base = d at h ⊢
  have hi : (UScalar.hcast .I64 d : Std.I64).val = d.bv.toInt := by
    change (d.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq]
  rw [← hi]
  by_contra far
  simp only [word,Bool.false_eq_true,ite_false,lift,bind_ok,bald_binary_write.signed32,
    core.convert.num.TryFromI32I64.try_from] at h
  rw [dite_eq_right far] at h
  simp [core.result.Result.ok,core.option.Option.map] at h

/-- Then the reference stores that distance too, unless it is so large that it wraps. -/
theorem near_fits {x base : Std.U64} (h : Near x base) (low : x.val < 2^63 ∧ base.val < 2^63) :
    ∃ v, LinkReference.Frames.relative x.val base.val = .ok v := by
  have is : (core.num.U64.wrapping_sub x base).bv.toInt = (x.val : Int)-base.val := by
    have e : (core.num.U64.wrapping_sub x base).bv = x.bv-base.bv := rfl
    have a : x.bv.toNat = x.val := rfl
    have b : base.bv.toNat = base.val := rfl
    rw [e,BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub,a,b]
    split <;> omega
  unfold Near at h
  rw [is] at h
  have good : (-2147483648 ≤ (x.val : Int)-base.val && (x.val : Int)-base.val < 2147483648) = true := by simp; omega
  exact ⟨_,by simp only [LinkReference.Frames.relative,good]; rfl⟩

/-- One run of rows. -/
theorem run_near (out : Slice Std.U8) (table : Slice (Std.U64 × Std.U64)) (base : Std.U64) :
    Gives (rows false false out table base) fun r => r.1 = .Ok () → ∀ t ∈ table.val, Near t.1 base ∧ Near t.2 base := by
  unfold rows rows_loop
  refine Gives.loops (fun s => ∀ t ∈ table.val.take s.2.val, Near t.1 base ∧ Near t.2 base) (fun ⟨o,k⟩ here => ?_) (by simp)
  simp only [rows_loop.body]
  by_cases more : k.val < table.val.length
  · rw [ite_eq_left (show k < Slice.len table by simpa using more)]
    have got : Slice.index_usize table k = ok table.val[k.val] := by simp [Slice.index_usize,more]
    have grown := List.take_succ_eq_append_getElem more
    rw [got,bind_ok]
    generalize table.val[k.val] = r at grown
    obtain ⟨code,record⟩ := r
    obtain ⟨j,succ,wsucc,jis⟩ := Straight.plusSize k 1#usize (by have := table.property; change _+1 ≤ _; omega)
    change j.val = k.val+1 at jis
    simp only [lift,bind_ok]
    refine Gives.step fun a one => ?_
    cases a with
    | none => exact Gives.ret nofun
    | some a =>
    refine Gives.step fun b two => ?_
    cases b with
    | none => exact Gives.ret nofun
    | some b =>
    simp only [succ,wsucc,bind_ok]
    repeat refine Gives.step fun _ _ => ?_
    refine Gives.ret ?_
    intro t ht
    simp only [jis,grown,List.mem_append,List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact here t ht
    · exact ⟨near_word one,near_word two⟩
  · rw [ite_eq_right (show ¬ k < Slice.len table by simpa using more)]
    refine Gives.ret fun _ t ht => here t ?_
    rwa [List.take_of_length_le (show table.val.length ≤ k.val by omega)]

theorem each_all {α β : Type} {f : α → Result β} {p : α → β → Prop} (h : ∀ x y, f x = ok y → p x y) : ∀ {xs : List α} {ys : List β},
    each f xs = ok ys → List.Forall₂ p xs ys
  | [], ys, run => by obtain rfl : [] = ys := by simpa [each] using run
                      exact .nil
  | x :: xs, ys, run => by
    obtain ⟨y,one,run⟩ := bound (show (f x >>= fun y => each f xs >>= fun ys => ok (y :: ys)) = ok ys from run)
    obtain ⟨rest,two,run⟩ := bound run
    obtain rfl : y :: rest = ys := by simpa using run
    exact .cons (h x y one) (each_all h two)

theorem zipped {α β γ : Type} {p : β → Prop} : ∀ {xs : List α} {ys : List β} {zs : List γ}, xs.length = ys.length →
    List.Forall₂ (fun x _ => p x.2) (xs.zip ys) zs → ∀ y ∈ ys, p y
  | [], [], _, _, _ => nofun
  | _ :: _, _ :: _, _, len, .cons h rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h
    · exact zipped (by simpa using len) rest y hy

/-- **If `write` succeeds, a signed 32-bit offset leads to each address in the header.** -/
theorem reached {par : Par} {out r : Slice Std.U8} {base frames : Std.U64} {table : Slice (Std.U64 × Std.U64)} {count : Std.U32}
    (size : out.val.length = 12+8*table.val.length) (ran : write false false par out base frames table count = ok (.Ok (),r)) :
    Near frames (core.num.U64.wrapping_add base 4#u64) ∧ ∀ t ∈ table.val, Near t.1 base ∧ Near t.2 base := by
  have back : Near frames (core.num.U64.wrapping_add base 4#u64) := by
    unfold write at ran
    simp only [lift,bind_ok] at ran
    obtain ⟨o,one,ran⟩ := bound ran
    cases o with
    | none => simp at ran
    | some o => exact near_word one
  obtain ⟨s,restore,n,width,len,run,_⟩ := prepared par out base frames table count size back
  rw [run] at ran
  obtain ⟨⟨x,after⟩,one,ran⟩ := bound ran
  refine ⟨back,?_⟩
  have pos' : 0 < RUN.val := by unfold RUN; decide
  have width' : n.val = 8*RUN.val := by rw [width]; unfold RUN; rfl
  have count : (pieces n.val s).length = (pieces RUN.val table).length := by
    have : RUN.val = 4096 := by unfold RUN; rfl
    simp only [ParLaws.pieces_length,this,width]; omega
  unfold threads rayon.iter.ParallelIterator.try_for_each.default at one
  obtain ⟨items,drive,one⟩ := bound one
  obtain ⟨items',drive',all⟩ := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64))
      (ParLaws.gives_chunks_mut par s n) (ParLaws.gives_chunks par table RUN)
  obtain rfl : items = items' := by simpa using drive.symm.trans drive'
  obtain ⟨ys,made,one⟩ := bound one
  rw [all] at made
  split at one
  · rename_i pass
    have each_ := each_all (p := fun x y => y.1 = .Ok () → ∀ t ∈ x.2.val, Near t.1 base ∧ Near t.2 base) (fun x y h => run_near x.1 x.2 base y h) made
    have good : List.Forall₂ (fun (x : Slice Std.U8 × Slice (Std.U64 × Std.U64)) _ => ∀ t ∈ x.2.val, Near t.1 base ∧ Near t.2 base)
        ((pieces n.val s).zip (pieces RUN.val table)) ys := by
      refine (List.forall₂_iff_get.mpr ⟨each_.length_eq,fun i h h' => ?_⟩)
      refine (List.forall₂_iff_get.mp each_).2 i h h' ?_
      have := List.all_eq_true.mp pass _ (List.get_mem ys ⟨i,h'⟩)
      cases e : (ys.get ⟨i,h'⟩).1 with
      | Ok u => rfl
      | Err e' => rw [e] at this; simp [core.result.Result.Insts.RayonIterPrivateTryTResultNeverE] at this
    have parts := zipped (p := fun t : Slice (Std.U64 × Std.U64) => ∀ r ∈ t.val, Near r.1 base ∧ Near r.2 base) count good
    intro t ht
    rw [← ParLaws.pieces_flatten _ pos'] at ht
    obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact parts q hq t ht
  · simp at one

#print axioms near_fits
#print axioms reached
end FrameHeaderReach

import FinishWhole
import FinishSample

/-! The assumptions of `finish_ends` hold together for a small link. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish.FinishSample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_script_types (OutSecs)

private theorem push_run {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run⟩ := bald_layout_bin_merge_dedup.push_returns (x := x) h
  exact ⟨w,run,pushed w run⟩

theorem look_finds : Finds (fun _ => True) look where
  get out n flags kind _ room := by
    unfold look
    split
    · rename_i k found
      obtain ⟨lt,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      have low : k < 2^32 := by omega
      rw [dite_eq_left low]
      refine .ret ⟨trivial,out.secs.val[k],?_,by simpa using is,.inl rfl⟩
      exact List.getElem?_eq_getElem lt
    · have low : out.secs.val.length < 2^32 := by omega
      rw [dite_eq_left low]
      obtain ⟨w,run,is⟩ := push_run out.secs (section_ n 0#u64 (flags &&& 2#u64)) (by scalar_tac)
      rw [run,bind_ok]
      refine .ret ⟨trivial,section_ n 0#u64 (flags &&& 2#u64),?_,rfl,.inr ⟨is,rfl,⟨0,rfl⟩⟩⟩
      show w.val[out.secs.val.length]? = _
      rw [is]; simp
  edit _ _ _ _ := trivial

private theorem list_vec {α : Type} (l : List α) (h) : (vec l h).val = l := by simp [vec]
private theorem list_slice {α : Type} (l : List α) (h) : (slice l h).val = l := by simp [slice]

private theorem index_input (k : Std.U32) (h : k.val ≠ 0) (low : 1 ≤ k.val) : ∃ i, bald_layout_bin_merge_core.MergeInputId.index (input k h) = ok i ∧ i.val = k.val - 1 := by
  obtain ⟨z,run,wraps,is⟩ := Straight.minus32 k 1#u32 low
  refine ⟨UScalar.cast .Usize z,?_,by rw [bald_layout_bin_merge_dedup.small_size]; exact is⟩
  first
    | show (do let i ← ok k; let i1 ← i - 1#u32; ok (UScalar.cast .Usize i1)) = _
      simp [run]
    | show (do let i ← ok k; let i1 ← lift (Std.U32.wrapping_sub i 1#u32); ok (UScalar.cast .Usize i1)) = _
      simp [lift,wraps]

/-- What `finish_ends` asks of its input. -/
theorem holds : Handed (fun _ => True) 2#usize handed before 10 := by
  refine ⟨by simp [handed,list_vec],by simp [handed,list_vec],?_,?_,?_,trivial,?_,?_,?_,?_,?_,?_,by decide,?_,?_,?_,?_,?_⟩
  · simp only [handed,list_vec]; intro m mm; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mm; rw [mm]
  · simp only [handed,list_vec]; intro a ma
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ma
    rcases ma with rfl | rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
  · simp only [handed,list_vec]; decide
  · simp only [handed,before,list_vec]; decide
  · simp only [before,list_vec]; intro t mt; rw [List.mem_singleton.mp mt]; exact ⟨0,rfl⟩
  · simp only [handed,list_vec]; decide
  · simp only [handed,list_vec]; intro d md
    simp only [List.mem_cons,List.not_mem_nil,or_false] at md
    rcases md with rfl | rfl <;> exact ⟨by simp [list_vec],by simp [list_vec]⟩
  · simp only [handed,list_vec]; intro d md a ma
    simp only [List.mem_cons,List.not_mem_nil,or_false] at md
    rcases md with rfl | rfl <;> simp only [list_vec,List.mem_cons,List.not_mem_nil,or_false] at ma <;> rcases ma with rfl | rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · simp only [before,list_vec]; intro t mt; rw [List.mem_singleton.mp mt]; decide
  · simp only [handed,list_vec]
    intro i lt regions of_
    obtain ⟨d0,z0,a0,h1,h2,h3,h4⟩ := of_ 0 (by decide)
    obtain ⟨d1,z1,a1,g1,g2,g3,g4⟩ := of_ 1 (by decide)
    have all : regions.val = [(z0,a0),(z1,a1)] := by
      refine List.ext_getElem? fun k => ?_
      match k with
      | 0 => exact h4
      | 1 => exact g4
      | k+2 => rw [List.getElem?_eq_none (by rw [regions.property]; show 2 ≤ k+2; omega)]; rfl
    simp only [List.getElem?_cons_zero,Option.some.injEq] at h1
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at g1
    subst h1; subst g1
    simp only [list_vec] at h2 h3 g2 g3
    rw [all]
    have : i = 0 ∨ i = 1 := by simp at lt; omega
    rcases this with rfl | rfl <;> simp at h2 h3 g2 g3 <;> subst h2 <;> subst h3 <;> subst g2 <;> subst g3 <;> decide
  · simp only [handed,list_vec]; decide
  · simp only [handed,list_vec]; decide
  · simp only [handed,list_vec]; decide
  · simp only [handed,list_vec]
    intro _ t table ht
    obtain ⟨i0,r0,v0⟩ := index_input 1#u32 (by decide) (by decide)
    obtain ⟨i1,r1,v1⟩ := index_input 2#u32 (by decide) (by decide)
    match t with
    | 0 =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      subst ht
      refine ⟨_,i0,0#u32,rfl,r0,by rw [v0]; rfl,by decide,fun row mr => ?_⟩
      simp only [list_slice,List.mem_cons,List.not_mem_nil,or_false] at mr
      rcases mr with rfl | rfl <;> refine ⟨by decide,fun d z hd hz => ?_⟩
      · obtain rfl := Option.some.inj hd
        simp only [list_vec] at hz
        obtain rfl := Option.some.inj hz
        decide
      · obtain rfl := Option.some.inj hd
        simp only [list_vec] at hz
        obtain rfl := Option.some.inj hz
        decide
    | 1 =>
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at ht
      subst ht
      refine ⟨_,i1,1#u32,rfl,r1,by rw [v1]; rfl,by decide,fun row mr => ?_⟩
      simp only [list_slice,List.mem_cons,List.not_mem_nil,or_false] at mr
      subst mr
      refine ⟨by decide,fun d z hd hz => ?_⟩
      obtain rfl := Option.some.inj hd
      simp only [list_vec] at hz
      obtain rfl := Option.some.inj hz
      decide
    | t+2 => simp at ht

private theorem at_three {α : Type} {P : Nat → α → Prop} {a b c : α} (h0 : P 0 a) (h1 : P 1 b) (h2 : P 2 c) : ∀ (i : Nat) (x : α), [a,b,c][i]? = some x → P i x
  | 0, _, h => by cases h; exact h0
  | 1, _, h => by cases h; exact h1
  | 2, _, h => by cases h; exact h2
  | _+3, _, h => by simp at h

/-- What it asks so that it returns. -/
theorem ready : Ready 2#usize .alone handed context places := by
  obtain ⟨i0,r0,v0⟩ := index_input 1#u32 (by decide) (by decide)
  obtain ⟨i1,r1,v1⟩ := index_input 2#u32 (by decide) (by decide)
  refine ⟨rfl,.ret (fun _ no => (by cases no)),fun _ _ => ⟨_,rfl⟩,⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ _ => ⟨_,rfl⟩,⟨by simp [handed,context,list_vec],?_,by simp [handed,context,list_vec],?_,?_⟩,?_,?_⟩
  · simp only [handed,list_vec]; decide
  · simp only [handed,list_vec]
    exact at_three ⟨i0,0#u32,r0,rfl,by rw [v0]; rfl⟩ ⟨i1,1#u32,r1,rfl,by rw [v1]; rfl⟩ ⟨i0,0#u32,r0,rfl,by rw [v0]; rfl⟩
  · simp only [handed,context,list_vec]
    intro _ i lt
    match i with
    | 0 => exact ⟨0#u32,_,rfl,rfl,by simp [list_slice]⟩
    | 1 => exact ⟨1#u32,_,rfl,rfl,by simp [list_slice]⟩
    | 2 => exact ⟨0#u32,_,rfl,rfl,by simp [list_slice]⟩
    | i+3 => simp at lt
  · simp only [Listed,context,places,list_vec,list_slice]
    exact at_three ⟨by decide,_,⟨2#u32,0#u64⟩,rfl,by simp [list_slice],rfl,rfl⟩ ⟨by decide,_,⟨2#u32,1#u64⟩,rfl,by simp [list_slice],rfl,rfl⟩
      ⟨by decide,_,⟨2#u32,2#u64⟩,rfl,by simp [list_slice],rfl,rfl⟩
  · simp only [places,list_slice]
    intro file mf p mp
    rw [List.mem_singleton.mp mf] at mp
    simp only [list_slice,List.mem_cons,List.not_mem_nil,or_false] at mp
    rcases mp with rfl | rfl | rfl | rfl <;> decide

/-- So this link is finished as the theorem says. The checker runs it: `WholeFinished` in `ShardRegionsCases`. -/
theorem applies : Ends finished fun r => ∀ merge many plan, r.1 = .Ok (merge,many,plan) → merge.maps.val.length = 3 ∧
    ∃ osec regions bases first size, Whole handed before.secs.val r.2.2.2.secs.val merge.maps.val osec (shards := 2#usize) regions bases first size :=
  (finish_ends .alone handed context before places look_finds look_finds (fun _ _ => .ret rfl) holds ready).imp fun r h merge many plan is => by
    obtain ⟨_,count,rest⟩ := h merge many plan is
    exact ⟨by rw [count]; simp [context,list_vec],rest⟩

#print axioms look_finds
#print axioms holds
#print axioms ready
#print axioms applies
end bald_layout_bin_merge_finish.FinishSample

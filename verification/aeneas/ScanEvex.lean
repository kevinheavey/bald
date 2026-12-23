import ScanLoads
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_x86_got_relax LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Forms

/-- The six bytes of an EVEX add that loads a thread pointer offset. -/
def Evex (a p0 p1 p2 op m : Nat) : Prop :=
  a = 0x62 ∧ (op = 1 ∨ op = 3) ∧ p0 &&& 0x6f = 0x64 ∧ p1 &&& 0x87 = 0x84 ∧ p2 &&& 0xf3 = 0x10 ∧ m &&& 0xc7 = 5

instance (a p0 p1 p2 op m) : Decidable (Evex a p0 p1 p2 op m) := by unfold Evex; infer_instance

private theorem evex_plain (a p0 p1 p2 op m : Nat) : (evexForm [a,p0,p1,p2,op,m]).isSome = decide (Evex a p0 p1 p2 op m) := by
  unfold evexForm ripReg Evex
  split
  · rename_i h
    simp only [List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    by_cases x : op = 1 ∨ op = 3
    · have yes : (op == 1 || op == 3) = true := by simpa using x
      by_cases y : p0 &&& 0x6f = 0x64 <;> by_cases z : p1 &&& 0x87 = 0x84 <;> by_cases w : p2 &&& 0xf3 = 0x10 <;>
        by_cases v : m &&& 0xc7 = 5 <;> simp [guard,x,yes,y,z,w,v]
    · have : ¬(op == 1 || op == 3) = true := by simpa using x
      simp [guard,this,x]
  · rename_i h
    have : ¬a = 0x62 := fun e => h p0 p1 p2 op m (by rw [e])
    simp [this]

private theorem less (x y : Std.Usize) (le : y.val ≤ x.val) : ∃ z, Usize.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  have := Usize.checked_sub_bv_spec x y
  split at this
  · rename_i z h; exact ⟨z,h,this.2.1⟩
  · omega

private theorem more (x y : Std.Usize) (le : x.val + y.val ≤ Std.Usize.max) :
    ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := Usize.checked_add_bv_spec x y
  split at this
  · rename_i z h; exact ⟨z,h,this.2.1⟩
  · scalar_tac

theorem masked (b k v : Std.U8) : (b &&& k = v) ↔ b.val &&& k.val = v.val := by
  rw [UScalar.eq_equiv,UScalar.val_and]

/-- Bald recognizes exactly the EVEX adds that the reference rewrites. -/
theorem evex_exact (s : Slice Std.U8) (r : Std.U64) (addend : Std.I64) (inside : r.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) : ∃ o, evex_gottpoff_add s r addend = ok o ∧
      o.isSome = ((evexForm (before (nats s) r.val 6)).isSome && decide (r.val + 4 ≤ s.val.length ∧ addend = (-4)#i64)) := by
  obtain ⟨c,run,fits,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec r)
  obtain ⟨off,rfl,at_⟩ := fits (by omega)
  rw [← at_] at inside ⊢
  clear at_ fits
  unfold evex_gottpoff_add
  simp only [run,core.result.Result.ok,core.option.Try.branch,bind_ok,bind_tc_ok,lift]
  by_cases six : 6 ≤ off.val
  swap
  · have : Usize.checked_sub off 6#usize = none := by
      have := Usize.checked_sub_bv_spec off 6#usize
      split at this
      · rename_i z h; exact absurd this.1 six
      · assumption
    refine ⟨none,by simp only [this,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],?_⟩
    simp [before,six,evexForm]
  obtain ⟨lo,subs,vl⟩ := less off 6#usize six
  obtain ⟨hi,adds,vh⟩ := more off 4#usize (by change off.val + 4 ≤ _; omega)
  replace vl : lo.val = off.val - 6 := vl
  replace vh : hi.val = off.val + 4 := vh
  simp only [subs,adds,core.option.Try.branch,bind_ok,bind_tc_ok]
  by_cases enough : off.val + 4 ≤ s.val.length
  swap
  · have : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨lo,hi⟩ = ok none :=
      ite_eq_right (fun h => enough (by rw [← vh]; exact h.2))
    refine ⟨none,by simp only [this,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],?_⟩
    simp [enough]
  have order : lo.val ≤ hi.val ∧ hi.val ≤ s.val.length := by omega
  obtain ⟨t,got,is⟩ : ∃ t : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨lo,hi⟩ = ok (some t) ∧
      t.val = s.val.slice lo.val hi.val := ⟨_,ite_eq_left order,by simp⟩
  have len : t.val.length = 10 := by rw [is]; simp only [List.slice,List.length_take,List.length_drop]; omega
  have ten : Slice.len t = 10#usize := UScalar.eq_of_val_eq len
  have at_ (i : Std.Usize) (lt : i.val < 10) : ∃ b : Std.U8, Slice.index_usize t i = ok b ∧ b.val = byte s (off.val - 6 + i.val) := by
    obtain ⟨b,rb,vb⟩ := single t i (by omega)
    refine ⟨b,rb,?_⟩
    rw [vb]
    unfold byte
    congr 1
    rw [List.getElem?_map,List.getElem?_map,is,List.slice,List.getElem?_take_of_lt (by omega),List.getElem?_drop,vl]
  obtain ⟨a,r0,v0⟩ := at_ 0#usize (by decide)
  obtain ⟨p0,r1,v1⟩ := at_ 1#usize (by decide)
  obtain ⟨p1,r2,v2⟩ := at_ 2#usize (by decide)
  obtain ⟨p2,r3,v3⟩ := at_ 3#usize (by decide)
  obtain ⟨op,r4,v4⟩ := at_ 4#usize (by decide)
  obtain ⟨m,r5,v5⟩ := at_ 5#usize (by decide)
  have bytes : before (nats s) off.val 6 = [a.val,p0.val,p1.val,p2.val,op.val,m.val] := by
    rw [before_bytes s off.val 6 six inside,v0,v1,v2,v3,v4,v5]
    rfl
  rw [bytes,evex_plain]
  simp only [got,core.option.Try.branch,bind_ok,bind_tc_ok,ten,ite_true,r0,r1,r2,r3,r4,r5]
  have first (X : Result (Option (Std.Array Std.U8 6#usize))) :
      (match a with | 98#uscalar => X | _ => ok none) = if a.val = 0x62 then X else ok none := by
    split
    · rfl
    · rename_i h
      have : ¬a.val = 0x62 := fun e => h (UScalar.eq_of_val_eq e)
      simp only [this,ite_false]
  have second (X : Result (Option (Std.Array Std.U8 6#usize))) :
      (match op with | 1#uscalar => X | 3#uscalar => X | _ => ok none) = if op.val = 1 ∨ op.val = 3 then X else ok none := by
    split
    · rfl
    · rfl
    · rename_i h k
      have h : ¬op.val = 1 := fun e => h (UScalar.eq_of_val_eq e)
      have k : ¬op.val = 3 := fun e => k (UScalar.eq_of_val_eq e)
      simp only [h,k,or_self,ite_false]
  have s0 := masked p0 111#u8 100#u8
  have s1 := masked p1 135#u8 132#u8
  have s2 := masked p2 243#u8 16#u8
  have s3 := masked m 199#u8 5#u8
  have never {P : Prop} [Decidable P] (h : ¬P) (X : Result (Option (Std.Array Std.U8 6#usize))) :
      (if P then X else ok none) = ok none := ite_eq_right h
  by_cases x : a.val = 0x62
  swap
  · refine ⟨none,(first _).trans (never x _),?_⟩
    simp [Evex,x]
  by_cases y : op.val = 1 ∨ op.val = 3
  swap
  · refine ⟨none,(first _).trans ((ite_eq_left x).trans ((second _).trans (never y _))),?_⟩
    simp [Evex,y]
  suffices all : ∃ o, _ = ok o ∧ _ by
    obtain ⟨o,go,is⟩ := all
    exact ⟨o,(first _).trans ((ite_eq_left x).trans ((second _).trans ((ite_eq_left y).trans go))),is⟩
  by_cases four : addend = (-4)#i64
  swap
  · exact ⟨none,by simp [four],by simp [four]⟩
  by_cases h0 : p0.val &&& 0x6f = 0x64
  swap
  · exact ⟨none,by simp [four,s0,h0],by simp [Evex,h0]⟩
  by_cases h1 : p1.val &&& 0x87 = 0x84
  swap
  · exact ⟨none,by simp [four,s0,h0,s1,h1],by simp [Evex,h1]⟩
  by_cases h2 : p2.val &&& 0xf3 = 0x10
  swap
  · exact ⟨none,by simp [four,s0,h0,s1,h1,s2,h2],by simp [Evex,h2]⟩
  by_cases h3 : m.val &&& 0xc7 = 5
  swap
  · exact ⟨none,by simp [four,s0,h0,s1,h1,s2,h2,s3,h3],by simp [Evex,h3]⟩
  refine (fun h : ∃ v, _ = ok (some v) => h.elim fun v h => ⟨some v,h,by simp [Evex,x,y,h0,h1,h2,h3,enough,four]⟩) ?_
  first | rw [Straight.shr _ 2#i32 (by decide),Straight.shr _ 1#i32 (by decide),Straight.shr _ 3#i32 (by decide)] | skip
  simp only [four,s0,h0,s1,h1,s2,h2,s3,h3,bne_self_eq_false,Bool.false_eq_true,ite_false,bne_iff_ne,ne_eq,not_true_eq_false,
    bind_ok,bind_tc_ok]
  have h0 := s0.mpr h0
  have h1 := s1.mpr h1
  have h2 := s2.mpr h2
  have h3 := s3.mpr h3
  simp only [masked] at h0 h1 h2 h3
  simp only [h0,h1,h2,h3,not_true_eq_false,ite_false]
  exact ⟨_,rfl⟩

#print axioms evex_exact
end Scan.Forms

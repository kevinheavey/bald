import ScanForms
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
namespace Scan.Forms

/-- The local-dynamic access at this field, if its rewritten code fits. -/
def ld (l : List Nat) (p : Nat) : Option (Form × Callee) :=
  (ldForm (before l p 3) (after l p 15)).filter fun x => Fits l.length p x.1

def ldKind (x : Form × Callee) : LdForm :=
  if x.2 = largeCallee then .Large else if x.2.delta = 5 then .Direct else .Indirect

private theorem after_two (s : Slice Std.U8) (p : Nat) (fits : p + 6 ≤ s.val.length) :
    (after (nats s) p 15).take 1 = [byte s (p+4)] ∧ (after (nats s) p 15).take 2 = [byte s (p+4),byte s (p+5)] := by
  have (n : Nat) (le : n ≤ 15) : (after (nats s) p 15).take n = after (nats s) p n := by
    simp [after,List.take_take,Nat.min_eq_left le]
  rw [this 1 (by decide),this 2 (by decide),after_bytes s p 1 (by omega),after_bytes s p 2 (by omega)]
  exact ⟨rfl,rfl⟩

def Lea (s : Slice Std.U8) (p : Nat) : Prop := 3 ≤ p ∧ byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61

instance (s p) : Decidable (Lea s p) := by unfold Lea; infer_instance

theorem ld_exact (s : Slice Std.U8) (p : Nat) (inside : p ≤ s.val.length) :
    (ld (nats s) p).map ldKind = if Lea s p then
      (if p + 9 ≤ s.val.length ∧ byte s (p+4) = 0xe8 then some .Direct
        else if p + 10 ≤ s.val.length ∧ byte s (p+4) = 0xff ∧ byte s (p+5) = 0x15 then some .Indirect
        else if Large s p then some .Large else none) else none := by
  unfold ld ldForm
  rw [before_three s p inside,large_after,size]
  by_cases head : Lea s p
  swap
  · rw [ite_eq_right head]
    have : ((if 3 ≤ p then [byte s (p-3),byte s (p-2),byte s (p-1)] else []) != [72,141,61]) = true := by
      split
      · rename_i three
        simp only [bne_iff_ne,ne_eq,List.cons.injEq,and_true]
        exact fun h => head ⟨three,h⟩
      · rfl
    rw [ite_eq_left this]
    rfl
  · rw [ite_eq_left head]
    obtain ⟨three,a,b,c⟩ := head
    rw [ite_eq_left three,a,b,c]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    have fit (n : Nat) (code : List Nat) (imm) (len : code.length = n) :
        Fits s.val.length p ⟨3,code,imm⟩ ↔ p + n ≤ s.val.length + 3 := by
      simp only [Fits,len]; omega
    by_cases two : p + 6 ≤ s.val.length
    · rw [(after_two s p two).1,(after_two s p two).2]
      simp only [beq_iff_eq,List.cons.injEq,and_true]
      by_cases direct : byte s (p+4) = 0xe8
      · have no : ¬Large s p := fun h => by have := h.2.1; omega
        simp only [direct,ite_true,and_true,no,ite_false]
        by_cases nine : p + 9 ≤ s.val.length
        · have := (fit 12 ([0x66,0x66,0x66] ++ loadTP) none rfl).mpr (by omega)
          simpa [nine,ldKind,largeCallee,loadTP] using this
        · have := mt (fit 12 ([0x66,0x66,0x66] ++ loadTP) none rfl).mp (by omega)
          simpa [nine,loadTP] using this
      · by_cases indirect : byte s (p+4) = 0xff ∧ byte s (p+5) = 0x15
        · have no : ¬Large s p := fun h => by have := h.2.1; omega
          simp only [indirect,and_self,and_true,no,ite_false,Nat.reduceEqDiff,and_false,ite_true]
          by_cases ten : p + 10 ≤ s.val.length
          · have := (fit 13 ([0x66,0x66,0x66,0x66] ++ loadTP) none rfl).mpr (by omega)
            simpa [ten,ldKind,largeCallee,loadTP] using this
          · have := mt (fit 13 ([0x66,0x66,0x66,0x66] ++ loadTP) none rfl).mp (by omega)
            simpa [ten,loadTP] using this
        · simp only [direct,indirect,and_false,ite_false,decide_eq_true_eq]
          by_cases large : Large s p
          · have := large.1
            have := (fit 22 ([0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] ++ loadTP) none rfl).mpr (by omega)
            simpa [large,ldKind,loadTP] using this
          · simp [large]
    · have large : ¬Large s p := fun h => by have := h.1; omega
      have nine : ¬p + 9 ≤ s.val.length := by omega
      have ten : ¬p + 10 ≤ s.val.length := by omega
      simp only [large,decide_false,Bool.false_eq_true,ite_false,nine,ten,false_and]
      rw [Option.map_eq_none_iff,Option.filter_eq_none_iff]
      intro x h
      rw [decide_eq_true_eq]
      split at h
      · cases h
        rw [fit 12 ([0x66,0x66,0x66] ++ loadTP) none rfl]
        omega
      split at h
      · cases h
        rw [fit 13 ([0x66,0x66,0x66,0x66] ++ loadTP) none rfl]
        omega
      cases h

/-- Bald recognizes exactly the local-dynamic accesses that the reference rewrites. -/
theorem tlsld_exact (s : Slice Std.U8) (r : Std.U64) (inside : r.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) :
    tlsld_form s r = ok ((ld (nats s) r.val).map ldKind) := by
  obtain ⟨off,cast,same⟩ := offset_exact s r inside
  rw [← same] at inside ⊢
  clear same
  let p := off.val
  rw [show off.val = p from rfl,ld_exact s p inside]
  obtain ⟨a4,r4,w4,v4⟩ := Straight.plusSize off 4#usize (by change off.val + 4 ≤ _; omega)
  obtain ⟨a5,r5,w5,v5⟩ := Straight.plusSize off 5#usize (by change off.val + 5 ≤ _; omega)
  obtain ⟨a6,r6,w6,v6⟩ := Straight.plusSize off 6#usize (by change off.val + 6 ≤ _; omega)
  obtain ⟨a9,r9,w9,v9⟩ := Straight.plusSize off 9#usize (by change off.val + 9 ≤ _; omega)
  obtain ⟨a10,r10,w10,v10⟩ := Straight.plusSize off 10#usize (by change off.val + 10 ≤ _; omega)
  replace v4 : a4.val = p + 4 := v4
  replace v5 : a5.val = p + 5 := v5
  replace v6 : a6.val = p + 6 := v6
  replace v9 : a9.val = p + 9 := v9
  replace v10 : a10.val = p + 10 := v10
  unfold tlsld_form
  simp only [cast,r4,w4,r5,w5,r6,w6,r9,w9,r10,w10,lift,bind_ok,bind_tc_ok]
  have low : off < 3#usize ↔ ¬3 ≤ p := by change off.val < 3 ↔ ¬3 ≤ off.val; omega
  have high : a5 > Slice.len s ↔ ¬p + 5 ≤ s.val.length := by change s.val.length < a5.val ↔ _; omega
  have nine : a9 ≤ Slice.len s ↔ p + 9 ≤ s.val.length := by change a9.val ≤ s.val.length ↔ _; omega
  have ten : a10 ≤ Slice.len s ↔ p + 10 ≤ s.val.length := by change a10.val ≤ s.val.length ↔ _; omega
  by_cases three : 3 ≤ p
  swap
  · have : ¬Lea s p := fun h => three h.1
    simp only [low,three,not_false_eq_true,ite_true,this,ite_false]
  by_cases five : p + 5 ≤ s.val.length
  swap
  · have large : ¬Large s p := fun h => by have := h.1; omega
    have n : ¬p + 9 ≤ s.val.length := by omega
    have m : ¬p + 10 ≤ s.val.length := by omega
    simp only [low,three,high,five,not_true_eq_false,not_false_eq_true,ite_true,ite_false,large,n,m,false_and,ite_self]
  obtain ⟨m3,s3,x3,y3⟩ := Straight.minusSize off 3#usize three
  replace y3 : m3.val = p - 3 := y3
  obtain ⟨t,rt,vt⟩ := pieces s m3 off (p-3) 3 y3 (by change off.val = off.val - 3 + 3; omega) (by omega)
  obtain ⟨b,qb,vb⟩ := single s a4 (by omega)
  rw [v4] at vb
  have call : b = 232#u8 ↔ byte s (p+4) = 0xe8 := by rw [← vb]; exact lits b 232#u8
  have head : ((List.range 3).map (fun k => byte s (p - 3 + k)) ≠ [72,141,61]) ↔ ¬Lea s p := by
    have : Lea s p ↔ byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61 := ⟨And.right,fun h => ⟨three,h⟩⟩
    rw [this]
    simp [show List.range 3 = [0,1,2] from rfl,show p-3+1 = p-2 by omega,show p-3+2 = p-1 by omega]
  simp only [low,three,high,five,not_true_eq_false,ite_false,s3,x3,rt,ne_exact,vt,bind_ok,bind_tc_ok,qb,call,nine,ten,
    large_exact s off inside room,decide_eq_true_eq]
  refine (if_congr head rfl rfl).trans ?_
  by_cases start : Lea s p
  swap
  · simp only [start,not_false_eq_true,ite_true,ite_false]
  simp only [start,not_true_eq_false,ite_false,ite_true]
  have same : off.val = p := rfl
  by_cases more : p + 10 ≤ s.val.length
  · obtain ⟨u,ru,vu⟩ := pieces s a4 a6 (p+4) 2 v4 v6 (by omega)
    have two : ((List.range 2).map (fun k => byte s (p + 4 + k)) = [255,21]) ↔ byte s (p+4) = 0xff ∧ byte s (p+5) = 0x15 := by
      simp [show List.range 2 = [0,1] from rfl]
    have less : p + 9 ≤ s.val.length := by omega
    simp only [more,less,ite_true,true_and,ru,eq_exact,vu,bind_ok,bind_tc_ok,same,decide_eq_true_eq]
    by_cases direct : byte s (p+4) = 0xe8
    · simp only [direct,ite_true]
    simp only [direct,ite_false]
    refine (if_congr two rfl rfl).trans ?_
    split <;> [rfl; (split <;> rfl)]
  · have large : ¬Large s p := fun h => by have := h.1; omega
    simp only [more,ite_false,false_and,same,large]
    split
    · rename_i direct
      simp only [direct,and_true]
      split <;> rfl
    · rename_i direct
      simp only [direct,and_false,ite_false]

#print axioms tlsld_exact
end Scan.Forms

import PeField

/-! What each plain field of a relocation holds afterwards. The formulas are
those of Bald's functions. `PeRelocApply` relates them to the meaning of each
relocation type. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field PeField
open PeLink.Reloc (low extend)
namespace PeRelocData
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

private theorem sum {n : Nat} (x y : BitVec n) : (x + y).toNat = low n (x.toNat + y.toNat) := by
  rw [BitVec.toNat_add,low]
  norm_cast

theorem section_number (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, section_number file input = ok (r,after) ∧ Edited file after input.field.val 2 r fun w =>
      input.target_section_number.map fun n => low 16 (w + n.val) := by
  cases is : input.target_section_number with
  | none => exact ⟨_,_,by follow [bald_pe_reloc_field.section_number,is],refused (fun _ => rfl) rfl⟩
  | some n =>
    by_cases room : input.field.val + 2 ≤ file.val.length
    · obtain ⟨a,back,run,value,same,put⟩ := inside 2#usize (n := 2) rfl file input.field room
      refine ⟨_,_,by follow [bald_pe_reloc_field.section_number,is,run],stored room rfl ((put _).is ?_)⟩
      rw [LeFields.value16]
      refine (sum _ _).trans ?_
      change low 16 ((core.num.U16.from_le_bytes a).val + n.val) = _
      rw [from16,value]
    · obtain ⟨back,run,keep⟩ := outside 2#usize file input.field room
      exact ⟨_,_,by follow [bald_pe_reloc_field.section_number,is,run],refused (fun h => absurd h room) (keep _)⟩

theorem add32 (file : Slice Std.U8) (p : Std.Usize) (v : Std.U64) :
    ∃ r after, add32 file p v = ok (r,after) ∧ Edited file after p.val 4 r fun w => some (low 32 (w + v.val)) := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    refine ⟨_,_,by follow [bald_pe_reloc_field.add32,run],stored room rfl ((put _).is ?_)⟩
    rw [LeFields.value32]
    refine (sum _ _).trans ?_
    change low 32 ((core.num.U32.from_le_bytes a).val + (v.bv.setWidth 32).toNat) = _
    rw [Stub.word32,value,BitVec.toNat_setWidth]
    change low 32 ((word file.val p.val 4 : Nat) + ((v.val % 2 ^ 32 : Nat) : Int)) = low 32 ((_ : Nat) + (v.val : Int))
    rw [← Int.natCast_add,← Int.natCast_add,low_nat,low_nat]
    omega
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [bald_pe_reloc_field.add32,run],refused (fun h => absurd h room) (keep _)⟩

theorem add64 (file : Slice Std.U8) (p : Std.Usize) (v : Std.U64) :
    ∃ r after, add64 file p v = ok (r,after) ∧ Edited file after p.val 8 r fun w => some (low 64 (w + v.val)) := by
  by_cases room : p.val + 8 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 8#usize (n := 8) rfl file p room
    refine ⟨_,_,by follow [bald_pe_reloc_field.add64,run],stored room rfl ((put _).is ?_)⟩
    rw [LeFields.value64]
    refine (sum _ _).trans ?_
    change low 64 ((core.num.U64.from_le_bytes a).val + v.val) = _
    rw [Stub.word64,value]
  · obtain ⟨back,run,keep⟩ := outside 8#usize file p room
    exact ⟨_,_,by follow [bald_pe_reloc_field.add64,run],refused (fun h => absurd h room) (keep _)⟩

theorem rva32 (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, rva32 file input = ok (r,after) ∧ Edited file after input.field.val 4 r fun w =>
      fitted .either 32 (extend 32 w + input.target_rva.val) := by
  by_cases room : input.field.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
    obtain ⟨va,_,_,_⟩ := int32 a
    obtain ⟨vt,_,_⟩ := nat64 input.target_rva
    obtain ⟨z,p,p',v⟩ := plus _ _ va vt (by omega)
    obtain ⟨r,b,write,done⟩ := checked_u32 a z
    rw [v] at done
    exact ⟨_,_,by follow [bald_pe_reloc_field.rva32,run,p,p',write],filled room value same put done⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
    exact ⟨_,_,by follow [bald_pe_reloc_field.rva32,run],refused (fun h => absurd h room) (keep _)⟩

theorem absolute32 (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, absolute32 file input = ok (r,after) ∧ Edited file after input.field.val 4 r fun w =>
      fitted .either 32 (extend 32 w + extend 64 input.target_rva.val) := by
  by_cases room : input.field.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
    obtain ⟨va,_,_,_⟩ := int32 a
    obtain ⟨vt,_,_⟩ := int64 input.target_rva
    obtain ⟨z,p,p',v⟩ := plus _ _ va vt (by omega)
    obtain ⟨r,b,write,done⟩ := checked_u32 a z
    rw [v] at done
    exact ⟨_,_,by follow [bald_pe_reloc_field.absolute32,run,p,p',write],filled room value same put done⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
    exact ⟨_,_,by follow [bald_pe_reloc_field.absolute32,run],refused (fun h => absurd h room) (keep _)⟩

theorem absolute_relative32 (file : Slice Std.U8) (input : RelocInput) (extra : Std.U16) :
    ∃ r after, absolute_relative32 file input extra = ok (r,after) ∧ Edited file after input.field.val 4 r fun w =>
      fitted .signed 32 (extend 32 w + extend 64 input.target_rva.val - input.image_base.val - input.site_rva.val
        - 4 - extra.val) := by
  by_cases room : input.field.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
    obtain ⟨va,_,_,_⟩ := int32 a
    obtain ⟨vt,_,_⟩ := int64 input.target_rva
    obtain ⟨vb,_,_⟩ := nat64 input.image_base
    obtain ⟨vs,_,_⟩ := nat64 input.site_rva
    obtain ⟨e,_,ve,_,_,_⟩ := nat16 extra
    obtain ⟨z1,p1,p1',v1⟩ := plus _ _ va vt (by omega)
    obtain ⟨z2,p2,p2',v2⟩ := minus _ _ v1 vb (by omega)
    obtain ⟨z3,p3,p3',v3⟩ := minus _ _ v2 vs (by omega)
    obtain ⟨z4,p4,p4',v4⟩ := minus (b := 4) _ 4#i128 v3 rfl (by omega)
    obtain ⟨z5,p5,p5',v5⟩ := minus _ _ v4 ve (by omega)
    obtain ⟨r,b,write,done⟩ := checked_i32 a z5
    rw [v5] at done
    exact ⟨_,_,by follow [bald_pe_reloc_field.absolute_relative32,run,e,p1,p1',p2,p2',p3,p3',p4,p4',p5,p5',write],
      filled room value same put done⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
    exact ⟨_,_,by follow [bald_pe_reloc_field.absolute_relative32,run],refused (fun h => absurd h room) (keep _)⟩

theorem absolute_rva32 (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, absolute_rva32 file input = ok (r,after) ∧ Edited file after input.field.val 4 r fun w =>
      let v := extend 64 input.target_rva.val - input.image_base.val + extend 32 w
      if v < 0 then none else fitted .either 32 v := by
  by_cases room : input.field.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
    obtain ⟨va,_,_,_⟩ := int32 a
    obtain ⟨vt,_,_⟩ := int64 input.target_rva
    obtain ⟨vb,_,_⟩ := nat64 input.image_base
    obtain ⟨z1,p1,p1',v1⟩ := minus _ _ vt vb (by omega)
    obtain ⟨z2,p2,p2',v2⟩ := plus _ _ v1 va (by omega)
    by_cases sign : z2 < 0#i128
    · have neg : z2.val < 0 := sign
      refine ⟨_,_,by follow [bald_pe_reloc_field.absolute_rva32,run,p1,p1',p2,p2',sign],refused (fun _ => ?_) same⟩
      rw [v2,value] at neg
      exact ite_eq_left neg
    · have pos : ¬z2.val < 0 := sign
      obtain ⟨r,b,write,done⟩ := checked_u32 a z2
      refine ⟨_,_,by follow [bald_pe_reloc_field.absolute_rva32,run,p1,p1',p2,p2',sign,write],
        filled room value same put ?_⟩
      rw [v2] at done pos
      exact (ite_eq_right pos).symm ▸ done
  · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
    exact ⟨_,_,by follow [bald_pe_reloc_field.absolute_rva32,run],refused (fun h => absurd h room) (keep _)⟩

/-- What `checked_add` returns. -/
private theorem checked (x y : Std.U64) : (U64.checked_add x y = none ∧ 2 ^ 64 ≤ x.val + y.val) ∨
    ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have h := U64.checked_add_bv_spec x y
  have m : Std.U64.max = 2 ^ 64 - 1 := by simp [U64.max,U64.numBits]
  cases e : U64.checked_add x y with
  | none => rw [e] at h; exact .inl ⟨rfl,by change Std.U64.max < x.val + y.val at h; omega⟩
  | some z => rw [e] at h; exact .inr ⟨z,rfl,h.2.1⟩

private theorem slow_address (a : Std.Array Std.U8 4#usize) (target base : Std.U64) :
    ∃ x y r b, core.convert.num.FromI128U64.from target + core.convert.num.FromI128U64.from base = ok x ∧
      Std.I128.wrapping_add (core.convert.num.FromI128U64.from target) (core.convert.num.FromI128U64.from base) = x ∧
      x + core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes a) = ok y ∧
      Std.I128.wrapping_add x (core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes a)) = y ∧
      write_checked_u32 a y = ok (r,b) ∧
      Filled a b r (fitted .either 32 (target.val + base.val + extend 32 (Stub.unsigned a.val))) := by
  obtain ⟨va,_,_,_⟩ := int32 a
  obtain ⟨vt,_,_⟩ := nat64 target
  obtain ⟨vb,_,_⟩ := nat64 base
  obtain ⟨x,p1,p1',v1⟩ := plus _ _ vt vb (by omega)
  obtain ⟨y,p2,p2',v2⟩ := plus _ _ v1 va (by omega)
  obtain ⟨r,b,write,done⟩ := checked_u32 a y
  exact ⟨x,y,r,b,p1,p1',p2,p2',write,v2 ▸ done⟩

theorem write_address32 (a : Std.Array Std.U8 4#usize) (target base : Std.U64) :
    ∃ r b, write_address32 a target base = ok (r,b) ∧
      Filled a b r (fitted .either 32 (target.val + base.val + extend 32 (Stub.unsigned a.val))) := by
  obtain ⟨x,y,r,b,p1,p1',p2,p2',write,done⟩ := slow_address a target base
  rcases checked target base with ⟨none,_⟩ | ⟨z,some,sum⟩
  · exact ⟨r,b,by follow [bald_pe_reloc_field.write_address32,none,p1,p1',p2,p2',write],done⟩
  by_cases near : z ≤ 6442450943#u64
  · have near' : z.val ≤ 6442450943 := near
    obtain ⟨_,va,_,_⟩ := int32 a
    obtain ⟨v,q,q',vv⟩ := PeField.plus64 _ _ (small64 z (by omega)) va (by omega)
    have top : ∃ t : Std.I64, 1#i64 <<< 32#i32 = ok t ∧ Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 32#i32) = t ∧
        t.val = 4294967296 :=
      ⟨_,Straight.sal _ _ (by decide),Straight.shlI64 _ _ (by decide),by decide⟩
    obtain ⟨t,s,s',vt⟩ := top
    by_cases low : v < t
    · have low' : v.val < t.val := low
      refine ⟨_,_,by follow [bald_pe_reloc_field.write_address32,some,near,q,q',s,s',low],?_⟩
      have fits : PeLink.Reloc.Fit.either.holds 32 (target.val + base.val + extend 32 (Stub.unsigned a.val)) = true := by
        simp only [PeLink.Reloc.Fit.holds,decide_eq_true_eq]; omega
      simp only [Filled,fitted,fits,ite_true,true_and]
      rw [LeFields.value32,cut32',vv,sum]
      norm_cast
    · exact ⟨r,b,by follow [bald_pe_reloc_field.write_address32,some,near,q,q',s,s',low,p1,p1',p2,p2',write],done⟩
  · exact ⟨r,b,by follow [bald_pe_reloc_field.write_address32,some,near,p1,p1',p2,p2',write],done⟩

private theorem slow_relative (a : Std.Array Std.U8 4#usize) (target site : Std.U64) (extra : Std.U16) :
    ∃ x y z u v r b, core.convert.num.FromI128U64.from target - core.convert.num.FromI128U64.from site = ok x ∧
      Std.I128.wrapping_sub (core.convert.num.FromI128U64.from target) (core.convert.num.FromI128U64.from site) = x ∧
      x - 4#i128 = ok y ∧ Std.I128.wrapping_sub x 4#i128 = y ∧ core.convert.num.FromI128U16.from extra = ok u ∧
      y - u = ok z ∧ Std.I128.wrapping_sub y u = z ∧
      z + core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes a) = ok v ∧
      Std.I128.wrapping_add z (core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes a)) = v ∧
      write_checked_i32 a v = ok (r,b) ∧
      Filled a b r (fitted .signed 32 (target.val - site.val - 4 - extra.val + extend 32 (Stub.unsigned a.val))) := by
  obtain ⟨va,_,_,_⟩ := int32 a
  obtain ⟨vt,_,_⟩ := nat64 target
  obtain ⟨vs,_,_⟩ := nat64 site
  obtain ⟨e,_,ve,_,_,_⟩ := nat16 extra
  obtain ⟨x,p1,p1',v1⟩ := minus _ _ vt vs (by omega)
  obtain ⟨y,p2,p2',v2⟩ := minus (b := 4) _ 4#i128 v1 rfl (by omega)
  obtain ⟨z,p3,p3',v3⟩ := minus _ _ v2 ve (by omega)
  obtain ⟨v,p4,p4',v4⟩ := plus _ _ v3 va (by omega)
  obtain ⟨r,b,write,done⟩ := checked_i32 a v
  exact ⟨x,y,z,_,v,r,b,p1,p1',p2,p2',e,p3,p3',p4,p4',write,v4 ▸ done⟩

theorem write_relative32 (a : Std.Array Std.U8 4#usize) (target site : Std.U64) (extra : Std.U16) :
    ∃ r b, write_relative32 a target site extra = ok (r,b) ∧
      Filled a b r (fitted .signed 32 (target.val - site.val - 4 - extra.val + extend 32 (Stub.unsigned a.val))) := by
  obtain ⟨x,y,z,u,v,r,b,p1,p1',p2,p2',e,p3,p3',p4,p4',write,done⟩ := slow_relative a target site extra
  by_cases low : target ≤ 4294967295#u64
  · by_cases low2 : site ≤ 4294967295#u64
    · have low' : target.val ≤ 4294967295 := low
      have low2' : site.val ≤ 4294967295 := low2
      obtain ⟨_,va,_,_⟩ := int32 a
      obtain ⟨_,e',_,ve,_,_⟩ := nat16 extra
      obtain ⟨w1,q1,q1',s1⟩ := PeField.minus64 _ _ (small64 target (by omega)) (small64 site (by omega)) (by omega)
      obtain ⟨w2,q2,q2',s2⟩ := PeField.minus64 (b := 4) _ 4#i64 s1 rfl (by omega)
      obtain ⟨w3,q3,q3',s3⟩ := PeField.minus64 _ _ s2 ve (by omega)
      obtain ⟨w4,q4,q4',s4⟩ := PeField.plus64 _ _ s3 va (by omega)
      have run : ∀ x y : Std.I64, x.val = -2147483648 → y.val = 2147483648 →
          decide (x.val ≤ w4.val ∧ w4.val < y.val) = PeLink.Reloc.Fit.signed.holds 32 w4.val := by
        intro x y hx hy
        rw [hx,hy]; simp only [PeLink.Reloc.Fit.holds,decide_eq_decide]; omega
      by_cases fits : PeLink.Reloc.Fit.signed.holds 32 w4.val = true
      · refine ⟨.Ok (),core.num.I32.to_le_bytes (IScalar.cast .I32 w4),?_,?_⟩
        · straight [bald_pe_reloc_field.write_relative32,low,low2,ite_true,q1,q1',q2,q2',q3,q3',q4,q4',e',window64]
          rw [run _ _ (by decide) (by decide)]
          simp only [fits,ite_true]
        · rw [s4] at fits
          simp only [Filled,fitted,fits,ite_true,true_and]
          rw [toI32,castI32',s4]
      · refine ⟨r,b,?_,done⟩
        straight [bald_pe_reloc_field.write_relative32,low,low2,ite_true,q1,q1',q2,q2',q3,q3',q4,q4',e',window64]
        rw [run _ _ (by decide) (by decide)]
        simp only [fits,Bool.false_eq_true,ite_false,bind_ok,p1,p1',p2,p2',e,p3,p3',p4,p4',write]
    · exact ⟨r,b,by follow [bald_pe_reloc_field.write_relative32,low,low2,p1,p1',p2,p2',e,p3,p3',p4,p4',write],done⟩
  · exact ⟨r,b,by follow [bald_pe_reloc_field.write_relative32,low,p1,p1',p2,p2',e,p3,p3',p4,p4',write],done⟩

theorem address32 (file : Slice Std.U8) (input : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16))
    (space : moves.val.length < Std.Usize.max) :
    ∃ r after moved, address32 file input moves = ok (r,after,moved) ∧ Moved moves moved r [(input.site_rva,3#u16)] ∧
      Edited file after input.field.val 4 r fun w =>
        fitted .either 32 (input.target_rva.val + input.image_base.val + extend 32 w) := by
  by_cases room : input.field.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
    obtain ⟨r,b,write,done⟩ := write_address32 a input.target_rva input.image_base
    have edited := filled (new := fun w => fitted .either 32 (input.target_rva.val + input.image_base.val + extend 32 w))
      room value same put done
    cases r with
    | Ok u =>
      obtain ⟨moved,push,is⟩ := pushed moves (input.site_rva,3#u16) space
      exact ⟨_,_,_,by follow [bald_pe_reloc_field.address32,run,write,BASED_HIGHLOW,push],is,edited⟩
    | Err e => exact ⟨_,_,_,by follow [bald_pe_reloc_field.address32,run,write],kept _ _ _,edited⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
    exact ⟨_,_,_,by follow [bald_pe_reloc_field.address32,run],kept _ _ _,refused (fun h => absurd h room) (keep _)⟩

theorem address64 (file : Slice Std.U8) (input : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16))
    (space : moves.val.length < Std.Usize.max) :
    ∃ r after moved, address64 file input moves = ok (r,after,moved) ∧ Moved moves moved r [(input.site_rva,10#u16)] ∧
      Edited file after input.field.val 8 r fun w => some (low 64 (w + input.target_rva.val + input.image_base.val)) := by
  by_cases room : input.field.val + 8 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 8#usize (n := 8) rfl file input.field room
    obtain ⟨moved,push,is⟩ := pushed moves (input.site_rva,10#u16) space
    refine ⟨_,_,_,by follow [bald_pe_reloc_field.address64,run,BASED_DIR64,push],is,stored room rfl ((put _).is ?_)⟩
    rw [LeFields.value64]
    refine (sum _ _).trans ?_
    change low 64 (((core.num.U64.from_le_bytes a).bv + input.target_rva.bv : BitVec 64).toNat + (input.image_base.val : Int)) = _
    rw [sum]
    change low 64 ((low 64 (((core.num.U64.from_le_bytes a).val : Nat) + (input.target_rva.val : Int)) : Nat) + (input.image_base.val : Int)) = _
    rw [Stub.word64,value]
    simp only [← Int.natCast_add,low_nat]
    omega
  · obtain ⟨back,run,keep⟩ := outside 8#usize file input.field room
    exact ⟨_,_,_,by follow [bald_pe_reloc_field.address64,run],kept _ _ _,refused (fun h => absurd h room) (keep _)⟩

theorem section_offset_error (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, section_offset file input = ok (r,after) ∧ Edited file after input.field.val 4 r (fun w =>
      input.target_section_offset.bind fun n =>
        if n.val ≤ 4294967295 then
          if input.machine.val = 0x14c then some (low 32 (w + n.val)) else fitted .either 32 (extend 32 w + n.val)
        else none) ∧
      (input.target_section_offset ≠ none → r ≠ .Err .NoSection) := by
  cases is : input.target_section_offset with
  | none => exact ⟨_,_,by follow [bald_pe_reloc_field.section_offset,is],refused (fun _ => rfl) rfl,fun h => absurd rfl h⟩
  | some n =>
    by_cases room : input.field.val + 4 ≤ file.val.length
    · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file input.field room
      by_cases big : n > 4294967295#u64
      · have big' : ¬n.val ≤ 4294967295 := by have : 4294967295 < n.val := big; omega
        exact ⟨_,_,by follow [bald_pe_reloc_field.section_offset,is,run,big],
          refused (fun _ => by simp only [Option.bind_some,big',ite_false]) same,fun _ h => by cases h⟩
      · have small : n.val ≤ 4294967295 := by have : ¬4294967295 < n.val := big; omega
        simp only [Option.bind_some,small,ite_true]
        by_cases x86 : input.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386
        · have x86' : input.machine.val = 0x14c := by rw [x86]; simp [bald_coff_types.IMAGE_FILE_MACHINE_I386]
          simp only [x86',ite_true]
          refine ⟨_,_,by follow [bald_pe_reloc_field.section_offset,is,run,big,x86],stored room rfl ((put _).is ?_),nofun⟩
          rw [LeFields.value32]
          refine (sum _ _).trans ?_
          change low 32 ((core.num.U32.from_le_bytes a).val + (n.bv.setWidth 32).toNat) = _
          rw [Stub.word32,value,BitVec.toNat_setWidth]
          change low 32 ((word file.val input.field.val 4 : Nat) + ((n.val % 2 ^ 32 : Nat) : Int)) = low 32 ((_ : Nat) + (n.val : Int))
          rw [Nat.mod_eq_of_lt (by omega)]
        · have x86' : ¬input.machine.val = 0x14c := fun h => x86 (UScalar.eq_of_val_eq (by
            rw [h]; simp [bald_coff_types.IMAGE_FILE_MACHINE_I386]))
          simp only [x86',ite_false]
          obtain ⟨va,_,_,_⟩ := int32 a
          obtain ⟨vt,_,_⟩ := nat64 n
          obtain ⟨z,p,p',v⟩ := plus _ _ va vt (by omega)
          obtain ⟨r,b,write,done,over⟩ := checked_u32_error a z
          rw [v] at done
          exact ⟨_,_,by follow [bald_pe_reloc_field.section_offset,is,run,big,x86,p,p',write],
            filled (new := fun w => fitted .either 32 (extend 32 w + n.val)) room value same put done,
            fun _ h => nomatch over _ h⟩
    · obtain ⟨back,run,keep⟩ := outside 4#usize file input.field room
      exact ⟨_,_,by follow [bald_pe_reloc_field.section_offset,is,run],refused (fun h => absurd h room) (keep _),fun _ h => by cases h⟩

theorem section_offset (file : Slice Std.U8) (input : RelocInput) :
    ∃ r after, section_offset file input = ok (r,after) ∧ Edited file after input.field.val 4 r fun w =>
      input.target_section_offset.bind fun n =>
        if n.val ≤ 4294967295 then
          if input.machine.val = 0x14c then some (low 32 (w + n.val)) else fitted .either 32 (extend 32 w + n.val)
        else none :=
  let ⟨r,after,run,h,_⟩ := section_offset_error file input
  ⟨r,after,run,h⟩

#print axioms absolute_rva32
#print axioms write_address32
#print axioms write_relative32

end PeRelocData

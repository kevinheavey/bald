import MachoHintWords

/-! Each group of instructions that `bald_macho_loh` writes does what the group before did. -/
open Aeneas Aeneas.Std Result bald_macho_loh MachoHintWords
open MachoLink.Meaning
open MachoLink.Reloc (pageOf)
open MachoLink.Image (bits)
namespace MachoHintGroups
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The new instructions have an effect that is known, and it is that of the old ones. -/
def Same (cell : Nat → Option Int) (new old : List (Nat × Nat)) : Prop := (run cell new).isSome = true ∧ run cell new = run cell old

/-- An address that Rust counts modulo 2^64. Only addresses in reach of code matter, and those are low. -/
def Is (t : Std.U64) (a : Int) : Prop := t.val < 2^63 → (t.val : Int) = a

private theorem far_lt (w : Nat) : -2^20 ≤ far w ∧ far w < 2^20 := ⟨BitVec.le_toInt _,BitVec.toInt_lt⟩
private theorem bits_lt (w : Nat) : bits w 10 12 < 4096 := Nat.mod_lt _ (by decide)

private theorem nop : NOP.val = nothing := by unfold NOP; rfl

private theorem is_of {t pc : Std.U64} {a k : Int} (low : pc.val < 2^62) (h : (t.val : Int) = a+2^64*k)
    (near : -2^40 ≤ a-pageOf pc.val ∧ a-pageOf pc.val < 2^40) : Is t a := fun small => by
  rw [pageOf] at near; omega

variable {cell : Nat → Option Int}

/-- `adrp; add` -/
theorem adrp_add (v w : Std.U32) (pc : Std.U64) (low : pc.val < 2^62) : ∃ o, adrp_add_target v pc w = ok o ∧ ∀ r t, o = some (r,t) →
    ∃ a : Int, Is t a ∧ t.val%4096 = bits w.val 10 12 ∧ v.val &&& 0x9f000000 = 0x90000000 ∧ r.val < 31 ∧ r.val = v.val%32 ∧
      a = pageOf pc.val+4096*far v.val+bits w.val 10 12 ∧ ∀ cell b, Makes cell pc.val b v.val w.val r.val a := by
  obtain ⟨o,run,is⟩ := adrp_add_target_is v w pc
  refine ⟨o,run,fun r t h => ?_⟩
  obtain ⟨page,not_,reg,add,base,dest,k,sum⟩ := is r t h
  have := far_lt v.val; have := bits_lt w.val
  refine ⟨_,is_of low sum (by omega),?_,page,by omega,reg,rfl,fun cell b => ?_⟩
  · rw [pageOf] at sum; omega
  · rw [reg]; exact makes_add page add not_ base dest

private theorem reach {t pc : Std.U64} {d a : Int} (low : pc.val < 2^62) (is : Is t a) (h : pageOf pc.val+d = t.val ∨ (pc.val : Int)+d = t.val)
    (near : -2^40 ≤ d ∧ d < 2^40) : (t.val : Int) = a := is (by rw [pageOf] at h; omega)

theorem near_same (pc t : Std.U64) (low : pc.val < 2^62) (r : Std.U32) (small : r.val < 32) {a : Int} (is : Is t a) :
    ∃ o, encode_adr pc t r = ok o ∧ ∀ x, o = some x → ∀ cell b, Makes cell pc.val b x.val nothing r.val a := by
  obtain ⟨o,run,o_is⟩ := encode_adr_is pc t r small
  refine ⟨o,run,fun x h cell b => ?_⟩
  obtain ⟨kind,reg,not_,aim⟩ := o_is x h
  have := far_lt x.val
  rw [← reach low is (.inr aim) (by omega),← aim,← reg]
  exact makes_near kind (by omega)

theorem short_adrp_add_same (v w : Std.U32) (pc : Std.U64) (low : pc.val < 2^62) : ∃ o, short_adrp_add v pc w = ok o ∧
    ∀ x y, o = some (x,y) → ∀ cell b, Same cell [(pc.val,x.val),(b,y.val)] [(pc.val,v.val),(b,w.val)] := by
  obtain ⟨o,run,o_is⟩ := adrp_add v w pc low
  unfold short_adrp_add
  rw [run]
  cases o with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some p =>
  obtain ⟨r,t⟩ := p
  obtain ⟨a,is,_,_,small,_,_,old⟩ := o_is r t rfl
  obtain ⟨o,run,o_is⟩ := near_same pc t low r (by omega) is
  simp only [bind_ok,branch_some]
  change ∃ o, Std.bind (encode_adr pc t r) _ = ok o ∧ _
  rw [run]
  cases o with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some x =>
  refine ⟨_,by simp only [bind_ok,branch_some]; rfl,?_⟩
  rintro _ _ ⟨⟩ cell b
  rw [nop]
  have new := (o_is x rfl cell b).run
  exact ⟨by rw [new]; rfl,by rw [new,(old cell b).run]⟩

private theorem stands {t pc : Std.U64} {m l : Std.U32} {a : Int} (low : pc.val < 2^62) (is : Is t a) (h : Stands pc.val m.val l.val t.val) :
    Stands pc.val m.val l.val a := by
  obtain ⟨k,size,at_⟩ := h.address
  have b : -2^18 ≤ MachoLink.extend 19 (bits l.val 5 19) ∧ MachoLink.extend 19 (bits l.val 5 19) < 2^18 := by
    have : bits l.val 5 19 < 2^19 := Nat.mod_lt _ (by decide)
    unfold MachoLink.extend; split_ifs <;> omega
  have : (0 : Int) ≤ 2^k*(bits m.val 10 12 : Nat) := by positivity
  rw [← is (by omega)]; exact h

/-- `adrp; ldr` -/
theorem short_adrp_ldr_same (v m : Std.U32) (pc at_ : Std.U64) (low : pc.val < 2^62) (low' : at_.val < 2^62) :
    ∃ o, short_adrp_ldr v pc m at_ = ok o ∧ ∀ x y, o = some (x,y) →
      ∀ cell, Same cell [(pc.val,x.val),(at_.val,y.val)] [(pc.val,v.val),(at_.val,m.val)] := by
  obtain ⟨b,shift,wrap,b_is⟩ := from_ m
  obtain ⟨o,page,o_is⟩ := adrp_page_is v pc
  unfold short_adrp_ldr
  simp only [lift,bind_ok,shift,wrap,page,bne_iff_ne,ne_eq,ite_not]
  split_ifs with h1 h2
  · exact ⟨none,rfl,by simp⟩
  · cases o with
    | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
    | some p =>
    obtain ⟨kind,k,p_is⟩ := o_is p rfl
    obtain ⟨o,load,o_is⟩ := literal_load_is m at_ p
    simp only [branch_some,bind_ok,load]
    cases o with
    | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
    | some l =>
    refine ⟨_,by simp only [bind_ok,branch_some]; rfl,?_⟩
    rintro _ _ ⟨⟩ cell
    have := far_lt v.val
    rw [nop]
    exact page_literal_same kind (fun e => h1 (UScalar.eq_of_val_eq (by rw [reg,e]; rfl))) (by rw [← b_is,h2,reg])
      (stands low' (is_of low p_is (by omega)) (o_is l rfl))
  · exact ⟨none,rfl,by simp⟩

/-- `adrp; add` and an access -/
theorem short_adrp_add_memory_same (v w m : Std.U32) (pc at_ : Std.U64) (load : Bool) (low : pc.val < 2^62) (low' : at_.val < 2^62) :
    ∃ o, short_adrp_add_memory v pc w m at_ load = ok o ∧ ∀ x y z, o = some (x,y,z) → ∀ cell b,
      Same cell [(pc.val,x.val),(b,y.val),(at_.val,z.val)] [(pc.val,v.val),(b,w.val),(at_.val,m.val)] := by
  obtain ⟨o,run,o_is⟩ := adrp_add v w pc low
  obtain ⟨c,shift,wrap,c_is⟩ := from_ m
  unfold short_adrp_add_memory
  rw [run]
  cases o with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some p =>
  obtain ⟨r,t⟩ := p
  obtain ⟨a,is,rest,page,small,reg_,a_is,old⟩ := o_is r t rfl
  simp only [bind_ok,branch_some]
  change ∃ o, Std.bind (m >>> 5#i32) _ = ok o ∧ _
  simp only [shift,wrap,bind_ok,lift,bne_iff_ne,ne_eq,ite_not]
  by_cases base : c &&& 31#u32 = r
  case neg => exact ⟨none,by simp only [base,ite_false],by simp⟩
  have base : m.val/32%32 = r.val ∧ c &&& 31#u32 = r := ⟨by rw [← c_is,base],base⟩
  simp only [base.2,ite_true]
  obtain ⟨f,fold,f_is⟩ := fold_is m t load
  have folded : ∃ o, (do
      let cf ← core.option.Try.branch f
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (v,NOP,val1))
      | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual (Std.U32 × Std.U32 × Std.U32) residual) = ok o ∧
        ∀ x y z, o = some (x,y,z) → ∀ cell b,
          Same cell [(pc.val,x.val),(b,y.val),(at_.val,z.val)] [(pc.val,v.val),(b,w.val),(at_.val,m.val)] := by
    cases f with
    | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
    | some l =>
    refine ⟨_,by simp only [bind_ok,branch_some]; rfl,?_⟩
    rintro _ _ _ ⟨⟩ cell b
    have h := f_is l rfl
    obtain ⟨k,size,offset⟩ := h.offset
    have new : Makes cell pc.val b v.val nothing r.val (pageOf pc.val+4096*far v.val) := by
      rw [reg_]; exact makes_page page (by omega)
    have kind : m.val &&& 0x3b000000 = 0x39000000 := by rw [← h.old,Nat.and_assoc]; rfl
    have kind' : l.val &&& 0x3b000000 = 0x39000000 := by rw [← h.old,← h.code,Nat.and_assoc]; rfl
    have size' : MachoLink.Reloc.scale (BitVec.ofNat 32 l.val) = some k := by rw [scale_opcode,h.code,← scale_opcode,size]
    rw [nop]
    refine fold_same (old cell b) new kind kind' h.code base.1 (by rw [h.base,base.1]) h.register size size' ?_ ?_ (by omega)
    · have := congrArg (Nat.cast (R := Int)) offset
      have rest := congrArg (Nat.cast (R := Int)) rest
      push_cast at this rest ⊢
      rw [this,rest,a_is]; ring
    · rcases h.safe with (e | e) | e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · refine .inr (.inr (.inl ?_))
        rw [Nat.and_assoc]; exact e
      · exact .inr (.inr (.inr (.inl (by rw [← base.1]; exact e))))
      · exact .inr (.inr (.inr (.inr (by rw [a_is,← rest,e]; simp))))
  cases load with
  | false => simp only [Bool.false_eq_true,ite_false,fold,bind_ok]; exact folded
  | true =>
  obtain ⟨o,lit,o_is⟩ := literal_load_is m at_ t
  simp only [ite_true,lit,bind_ok,fold]
  cases o with
  | none => exact folded
  | some l =>
  refine ⟨_,rfl,?_⟩
  rintro _ _ _ ⟨⟩ cell b
  rw [nop]
  exact literal_same (old cell b) base.1 (stands low' is (o_is l rfl))

/-- `adrp` and a load from the GOT -/
theorem short_got_same (r : Std.U32) (pc t : Std.U64) (low : pc.val < 2^62) (small : r.val < 32) {a : Int} (is : Is t a) :
    ∃ o, short_got pc r t = ok o ∧ ∀ x y, o = some (x,y) → ∀ cell b, Makes cell pc.val b x.val y.val r.val a := by
  obtain ⟨o,run,o_is⟩ := near_same pc t low r small is
  unfold short_got
  rw [run]
  cases o with
  | some x =>
    refine ⟨_,by simp only [bind_ok]; rfl,?_⟩
    rintro _ _ ⟨⟩ cell b
    rw [nop]; exact o_is x rfl cell b
  | none =>
  obtain ⟨o,run,o_is⟩ := encode_adrp_add_is pc t r small
  refine ⟨o,by simp only [bind_ok]; exact run,fun x y h cell b => ?_⟩
  obtain ⟨page,reg,not_,add,dest,base,sum⟩ := o_is x y h
  have := far_lt x.val; have := bits_lt y.val
  rw [← reach low is (.inl (by rw [← add_assoc]; exact sum)) (by omega),← sum,← reg]
  exact makes_add page add (by omega) (by omega) (by omega)

theorem short_got_memory_same (r v w m : Std.U32) (pc t at_ : Std.U64) (load : Bool) (low : pc.val < 2^62) (low' : at_.val < 2^62)
    (small : r.val < 32) {a : Int} (is : Is t a) : ∃ o, short_got_memory pc r t m at_ load = ok o ∧ ∀ x y z, o = some (x,y,z) →
      ∀ cell b, Makes cell pc.val b v.val w.val r.val a →
        Same cell [(pc.val,x.val),(b,y.val),(at_.val,z.val)] [(pc.val,v.val),(b,w.val),(at_.val,m.val)] := by
  obtain ⟨c,shift,wrap,c_is⟩ := from_ m
  unfold short_got_memory
  simp only [shift,wrap,bind_ok,lift,bne_iff_ne,ne_eq,ite_not]
  by_cases kind : m &&& 973078528#u32 = 939524096#u32
  case neg => exact ⟨none,by simp only [kind,ite_false],by simp⟩
  by_cases base : c &&& 31#u32 = r
  case neg => exact ⟨none,by simp only [kind,base,ite_true,ite_false],by simp⟩
  have base : m.val/32%32 = r.val ∧ c &&& 31#u32 = r := ⟨by rw [← c_is,base],base⟩
  simp only [kind,base.2,ite_true]
  obtain ⟨f,got,f_is⟩ := short_got_same r pc t low small is
  have kept : ∃ o, (do
      let cf ← core.option.Try.branch f
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => let (first,second) := val; ok (some (first,second,m))
      | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual (Std.U32 × Std.U32 × Std.U32) residual) = ok o ∧
        ∀ x y z, o = some (x,y,z) → ∀ cell b, Makes cell pc.val b v.val w.val r.val a →
          Same cell [(pc.val,x.val),(b,y.val),(at_.val,z.val)] [(pc.val,v.val),(b,w.val),(at_.val,m.val)] := by
    cases f with
    | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
    | some p =>
    refine ⟨some (p.1,p.2,m),by simp only [bind_ok,branch_some]; rfl,?_⟩
    rintro _ _ _ ⟨⟩ cell b old
    exact access_same old (f_is p.1 p.2 rfl cell b) ((mask _ _ _).mp kind) base.1
  cases load with
  | false => simp only [Bool.false_eq_true,ite_false,got,bind_ok]; exact kept
  | true =>
  obtain ⟨o,lit,o_is⟩ := literal_load_is m at_ t
  simp only [ite_true,lit,bind_ok,got]
  cases o with
  | none => exact kept
  | some l =>
  refine ⟨_,rfl,?_⟩
  rintro _ _ _ ⟨⟩ cell b old
  rw [nop]
  exact literal_same old base.1 (stands low' is (o_is l rfl))

#print axioms short_adrp_add_same
#print axioms short_adrp_ldr_same
#print axioms short_adrp_add_memory_same
#print axioms short_got_same
#print axioms short_got_memory_same
end MachoHintGroups

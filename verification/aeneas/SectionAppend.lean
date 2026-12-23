import LayoutBinSerial
import RunPacking
import Straight

/-! Bald's binning puts each input section, or each run of one file's
sections, at the end of its output section. This is one step of
`RunPacking.pack`, so the facts about packed sections hold for its offsets. -/
open Aeneas Aeneas.Std Result
namespace SectionAppend
-- Subtraction is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false
open bald_layout_bin_serial
open RunPacking (up)

abbrev Section := bald_layout_merge_types.OutputSection

/-- The type invariant of `Pow2Alignment`: only its checked constructors make one. -/
def Power (a : Std.U64) : Prop := ∃ k < 64, a.val = 2^k

theorem Power.pos {a : Std.U64} (h : Power a) : 0 < a.val := by
  obtain ⟨k,_,h⟩ := h
  rw [h]
  exact Nat.two_pow_pos k

private theorem clear (x m : BitVec 64) (k : Nat) (h : m.toNat = 2^k - 1) :
    (x &&& ~~~m).toNat = x.toNat / 2^k * 2^k := by
  have same : x &&& ~~~m = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    have bit : m.getLsbD i = decide (i < k) := by
      rw [BitVec.getLsbD,h,Nat.testBit_two_pow_sub_one]
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,bit,lt]
    by_cases low : i < k
    · simp [low]
    · simp [low,Nat.add_sub_cancel' (Nat.le_of_not_lt low)]
  rw [same,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.isLt)

/-- Alignment fails only if the padded offset does not fit in 64 bits. -/
theorem aligned (a x : Std.U64) (h : Power a) :
    ∃ r, bald_arithmetic.Pow2Alignment.checked_align_up a x = ok r ∧
      r.map UScalar.val = if x.val + (a.val - 1) < 2^64 then some (up a.val x.val) else none := by
  obtain ⟨k,_,pow⟩ := h
  have pos : 1 ≤ a.val := pow ▸ Nat.two_pow_pos k
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 a 1#u64 (by scalar_tac)
  replace mv : m.val = a.val - 1 := by scalar_tac
  have sum := Std.U64.checked_add_bv_spec x m
  unfold bald_arithmetic.Pow2Alignment.checked_align_up
  simp only [sub,wrap,lift,bind_ok]
  cases e : Std.U64.checked_add x m with
  | none =>
    rw [e] at sum
    refine ⟨none,by simp,?_⟩
    rw [ite_eq_right (by simp only at sum; scalar_tac)]
    rfl
  | some y =>
    rw [e] at sum
    simp only at sum
    refine ⟨some (y &&& ~~~m),by simp [bald_arithmetic.Pow2Alignment.align_down,sub,wrap,lift],?_⟩
    rw [ite_eq_left (by have := y.hBounds; scalar_tac)]
    have low : (y &&& ~~~m).val = y.val / 2^k * 2^k := clear y.bv m.bv k (by change m.val = _; omega)
    rw [Option.map_some,low]
    unfold up
    rw [← pow,sum.2.1,mv]

theorem placed (cursor a advance : Std.U64) (h : Power a) :
    ∃ r, place cursor a advance = ok r ∧
      if cursor.val + (a.val - 1) < 2^64 ∧ up a.val cursor.val + advance.val < 2^64 then
        ∃ o e, r = .Ok (o,e) ∧ o.val = up a.val cursor.val ∧ e.val = up a.val cursor.val + advance.val
      else ∃ s, r = .Err s := by
  obtain ⟨r,run,value⟩ := aligned a cursor h
  unfold place
  rw [run]
  cases r with
  | none =>
    refine ⟨_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]; rfl,?_⟩
    have : ¬cursor.val + (a.val - 1) < 2^64 := fun yes => by
      rw [ite_eq_left yes] at value
      cases value
    rw [ite_eq_right fun both => this both.1]
    exact ⟨_,rfl⟩
  | some o =>
    have fits : cursor.val + (a.val - 1) < 2^64 := by
      by_contra no
      rw [ite_eq_right no] at value
      cases value
    simp only [fits,ite_true,Option.map_some,Option.some.injEq] at value
    have sum := Std.U64.checked_add_bv_spec o advance
    cases e : Std.U64.checked_add o advance with
    | none =>
      rw [e] at sum
      refine ⟨_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,lift,e]; rfl,?_⟩
      rw [ite_eq_right fun both => by simp only at sum; scalar_tac]
      exact ⟨_,rfl⟩
    | some z =>
      rw [e] at sum
      simp only at sum
      refine ⟨_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,e]; rfl,?_⟩
      have := z.hBounds
      rw [ite_eq_left ⟨fits,by scalar_tac⟩]
      exact ⟨o,z,rfl,value,by rw [sum.2.1,value]⟩

/-- What an input leaves of an output section. Nothing else changes. -/
structure Appended (old new : Section) (kind : Std.U32) (a advance offset : Std.U64) : Prop where
  start : offset.val = up a.val old.size.val
  size : new.size.val = offset.val + advance.val
  align : new.align.val = max old.align.val a.val
  /-- The section stays zero-filled only while each input is. -/
  kind : new.sh_type = if old.sh_type = 8#u32 then kind else old.sh_type
  rest : new = {old with size := new.size, align := new.align, sh_type := new.sh_type}

/-- `append` succeeds if the padded section fits in 64 bits. -/
theorem append_exact (old : Section) (kind : Std.U32) (a advance : Std.U64) (h : Power a) :
    ∃ r new, append old kind a advance = ok (r,new) ∧
      if old.size.val + (a.val - 1) < 2^64 ∧ up a.val old.size.val + advance.val < 2^64 then
        ∃ offset, r = .Ok offset ∧ Appended old new kind a advance offset
      else ∃ s, r = .Err s := by
  obtain ⟨r,run,value⟩ := placed old.size a advance h
  have type_ : (if old.sh_type = 8#u32 then if kind != 8#u32 then ok kind else ok old.sh_type else ok old.sh_type) =
      ok (if old.sh_type = 8#u32 then kind else old.sh_type) := by
    split
    · split
      · rfl
      · rename_i zero same
        have : kind = 8#u32 := UScalar.eq_of_val_eq (by simpa using same)
        rw [zero,this]
    · rfl
  unfold append
  simp only [bald_elf_types.SHT_NOBITS,bald_arithmetic.Pow2Alignment.get,type_,bind_ok,lift,run]
  split at value
  · rename_i fits
    obtain ⟨o,e,rfl,ov,ev⟩ := value
    refine ⟨.Ok o,_,by simp [core.result.Result.Insts.CoreOpsTry.branch]; rfl,?_⟩
    rw [ite_eq_left fits]
    refine ⟨o,rfl,ov,by simp only [ev,ov],?_,rfl,rfl⟩
    simp only [core.cmp.impls.OrdU64.max]
    split <;> scalar_tac
  · rename_i no
    obtain ⟨s,rfl⟩ := value
    refine ⟨.Err s,_,by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]; rfl,?_⟩
    rw [ite_eq_right no]
    exact ⟨s,rfl⟩

/-! ## Many inputs -/

structure Input where
  kind : Std.U32
  align : Std.U64
  room : Std.U64

def Input.item (x : Input) : RunPacking.Item := ⟨x.align.val,x.room.val⟩

/-- The inputs of one output section, appended in this order. -/
inductive Filled : Section → List Input → List Std.U64 → Section → Prop
  | none {s} : Filled s [] [] s
  | next {s t u x xs o os} : append s x.kind x.align x.room = ok (.Ok o,t) → Filled t xs os u →
      Filled s (x :: xs) (o :: os) u

theorem filled_pack {s t : Section} {xs os} (h : Filled s xs os t) (pow : ∀ x ∈ xs, Power x.align) :
    (os.map UScalar.val,t.size.val) = RunPacking.pack s.size.val (xs.map Input.item) := by
  induction h with
  | none => rfl
  | @next s t u x xs o os run _ ih =>
    obtain ⟨r,new,run',value⟩ := append_exact s x.kind x.align x.room (pow x (by simp))
    have eq := run.symm.trans run'
    simp only [ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    split at value
    · obtain ⟨o',same,done_⟩ := value
      cases same
      have := ih fun y m => pow y (by simp [m])
      rw [done_.size,done_.start] at this
      simp only [List.map_cons,RunPacking.pack,Input.item] at this ⊢
      rw [← this,done_.start]
    · obtain ⟨_,no⟩ := value
      cases no

/-- Every input is aligned and inside its output section, and ends before the
next one starts. -/
theorem filled_apart {s t : Section} {xs os} (h : Filled s xs os t) (pow : ∀ x ∈ xs, Power x.align) :
    (∀ e ∈ xs.zip os, e.2.val % e.1.align.val = 0 ∧ e.2.val + e.1.room.val ≤ t.size.val) ∧
      (xs.zip os).Pairwise fun a b => a.2.val + a.1.room.val ≤ b.2.val := by
  have same := filled_pack h pow
  have pos : ∀ x ∈ xs.map Input.item, 0 < x.align := by
    intro x m
    obtain ⟨y,there,rfl⟩ := List.mem_map.mp m
    exact (pow y there).pos
  have offsets := congrArg Prod.fst same
  have stop := congrArg Prod.snd same
  have fits := RunPacking.pack_fits s.size.val _ pos
  have ordered := RunPacking.pack_ordered s.size.val _ pos
  simp only at offsets stop
  rw [← offsets,List.zip_map] at fits ordered
  rw [← stop] at fits
  constructor
  · intro e m
    exact (fits _ (List.mem_map_of_mem m)).2
  · exact List.pairwise_map.mp ordered

#print axioms append_exact
#print axioms filled_apart
end SectionAppend

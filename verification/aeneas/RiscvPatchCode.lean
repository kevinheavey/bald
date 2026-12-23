import ElfReplaceRelocRiscv64
import RiscvBranch
import RiscvRun
import MessageText
import WordBytes

/-! Run the RISC-V code that a patch writes. A moved function's jump reaches its body and keeps the return address.
A stub jumps to the address in the slot, and a linkage entry is read as the slot that it loads. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reloc_riscv64
namespace RiscvPatchCode
open CodeRun Riscv WordBytes
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- The displacement from one address to another. -/
def delta (pc target : Std.U64) : BitVec 64 := target.bv - pc.bv
/-- What `auipc` and a signed 12-bit offset span together. -/
def Pair (d : BitVec 64) : Prop := -2^31 - 2048 ≤ d.toInt ∧ d.toInt < 2^31 - 2048
/-- What `jal` spans. -/
def Near (d : BitVec 64) : Prop := -2^20 ≤ d.toInt ∧ d.toInt < 2^20
instance (d) : Decidable (Pair d) := inferInstanceAs (Decidable (_ ∧ _))
instance (d) : Decidable (Near d) := inferInstanceAs (Decidable (_ ∧ _))

theorem emitted (s : Slice Std.U32) (room : 4 * s.val.length ≤ Std.Usize.max) :
    ∃ v, code.words s = ok v ∧ v.val = bytes s.val := by
  obtain ⟨v,run,is⟩ := collected code.words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32ArrayU84
    (fun _ => by simp [code.words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32ArrayU84.call_mut,lift]) s room
  exact ⟨v,by simpa [code.words,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.flat_map.default] using run,is⟩

theorem distance_ok (pc target : Std.U64) :
    code.distance pc target = ok (if Pair (delta pc target) then some ⟨delta pc target⟩ else none) := by
  have same : core.num.I64.wrapping_sub (UScalar.hcast .I64 target) (UScalar.hcast .I64 pc) = ⟨delta pc target⟩ := by
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    change target.bv.setWidth 64 - pc.bv.setWidth 64 = _
    simp [delta]
  generalize delta pc target = d at same
  have lo : -2^63 ≤ d.toInt := BitVec.le_toInt d
  have hi : d.toInt < 2^63 := BitVec.toInt_lt
  have value : (⟨d⟩ : Std.I64).val = d.toInt := rfl
  have spec := I64.checked_add_bv_spec (⟨d⟩ : Std.I64) 2048#i64
  simp only [code.distance,lift,bind_ok,same]
  cases e : I64.checked_add (⟨d⟩ : Std.I64) 2048#i64 with
  | none =>
    rw [show core.num.checked_add_IScalar (⟨d⟩ : Std.I64) 2048#i64 = none from e] at spec
    have no : ¬ Pair d := by
      intro h; have := h.1; have := h.2
      simp only [value] at spec
      scalar_tac
    simp [core.option.Try.branch,core.option.FromResidual.from_residual,no]
  | some x =>
    rw [show core.num.checked_add_IScalar (⟨d⟩ : Std.I64) 2048#i64 = some x from e] at spec
    have eq : x.val = d.toInt + 2048 := by have := spec.2.2.1; rw [this,value]; rfl
    simp only [core.option.Try.branch,bind_ok,core.convert.num.TryFromI32I64.try_from]
    have iff_ : (-2^31 ≤ x.val ∧ x.val < 2^31) ↔ Pair d := by unfold Pair; omega
    by_cases h : Pair d
    · rw [dite_eq_left (iff_.mpr h)]
      simp [h,core.result.Result.ok,core.option.Option.map,code.distance.closure.Insts.CoreOpsFunctionFnOnceTupleI32I64.call_once]
    · rw [dite_eq_right (mt iff_.mp h)]
      simp [h,core.result.Result.ok,core.option.Option.map]

-- The crate's translation has its own copy of the proved encoders.
local notation "patchHi" => bald_elf_replace_reloc_riscv64.bald_riscv_encoding.patch_hi20
local notation "patchLo" => bald_elf_replace_reloc_riscv64.bald_riscv_encoding.patch_lo12_i

theorem pair (d : BitVec 64) (fits : Pair d) (j : Std.U32) :
    ∃ hi lo, patchHi 0xe17#u32 ⟨d⟩ = ok hi ∧ patchLo j ⟨d⟩ = ok lo ∧
      immU hi.bv + immI lo.bv = d ∧ hi.bv &&& 0xfff#32 = 0xe17#32 ∧ lo.bv &&& 0xfffff#32 = j.bv &&& 0xfffff#32 := by
  obtain ⟨hi,lo,_,a,b,_,sum,_,c,e,_⟩ := RiscvBranch.pair_reaches 0#64 ⟨d⟩ 0xe17#u32 j j fits
  refine ⟨hi,lo,a,b,?_,c,e⟩
  have : 0#64 + immU hi.bv + immI lo.bv = 0#64 + d := sum
  simpa using this

/-- The fields that the opcode masks fix. -/
theorem fields {w : BitVec 32} {k : BitVec 32} (h : w &&& 0xfffff#32 = k) :
    op w = k.extractLsb' 0 7 ∧ rd w = (k.extractLsb' 7 5).toNat ∧ funct3 w = k.extractLsb' 12 3 ∧
      rs1 w = (k.extractLsb' 15 5).toNat := by
  subst h
  refine ⟨?_,congrArg BitVec.toNat ?_,?_,congrArg BitVec.toNat ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp [op,funct3])

theorem upper_fields {w : BitVec 32} {k : BitVec 32} (h : w &&& 0xfff#32 = k) :
    op w = k.extractLsb' 0 7 ∧ rd w = (k.extractLsb' 7 5).toNat := by
  subst h
  refine ⟨?_,congrArg BitVec.toNat ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp [op,funct3])

theorem even (d : BitVec 64) : (d &&& 1#64 = 0#64) ↔ d.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and]
  simp [Nat.and_one_is_mod]

theorem aligned {x : BitVec 64} (h : x.toNat % 2 = 0) : x &&& ~~~1#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have low : x.getLsbD 0 = false := by simp [BitVec.getLsbD,Nat.testBit_zero,h]
  interval_cases i <;> simp_all

theorem reached (pc target : Std.U64) : pc.bv + delta pc target = target.bv := by
  unfold delta; rw [BitVec.add_comm]; exact BitVec.sub_add_cancel ..

/-- Running the jump at `pc` ends at `target` after at most two instructions. It changes no register,
or only `t3` where the body is out of the reach of `jal`. -/
def Jumps (code : List (BitVec 32)) (pc target : Std.U64) : Prop :=
  ∀ load m, m.pc = pc.bv → ∃ n m', n ≤ 2 ∧ run (step load) pc.bv code n m = some m' ∧ m'.pc = target.bv ∧
    (∀ r, r ≠ 28 → m'.reg r = m.reg r) ∧ (Near (delta pc target) → m'.reg = m.reg)

/-- A stub jumps to the address that its slot holds, through `t3` and with its own end in `t1`. -/
def Calls (code : List (BitVec 32)) (pc slot : Std.U64) : Prop :=
  ∀ load m, m.pc = pc.bv → ∃ m', run (step load) pc.bv code 3 m = some m' ∧ m'.pc = load slot.bv &&& ~~~1#64 ∧
    m'.reg 28 = load slot.bv ∧ m'.reg 6 = pc.bv + 12#64 ∧ ∀ r, r ≠ 28 → r ≠ 6 → m'.reg r = m.reg r

/-- An `auipc t3`, a load of `t3` from `t3` and a `jalr t1, t3` reach the slot. -/
theorem calls (pc slot : Std.U64) (hi lo : BitVec 32) (rest : List (BitVec 32)) (h : hi &&& 0xfff#32 = 0xe17#32)
    (l : lo &&& 0xfffff#32 = 0xe3e03#32) (sum : pc.bv + (immU hi + immI lo) = slot.bv) :
    Calls (hi :: lo :: 0xe0367#32 :: rest) pc slot := by
  intro load m start
  obtain ⟨o,d⟩ := upper_fields h
  obtain ⟨o',d',f',s'⟩ := fields l
  replace o : op hi = 0x17#7 := o
  replace d : rd hi = 28 := d
  replace o' : op lo = 0x03#7 := o'
  replace d' : rd lo = 28 := d'
  replace f' : funct3 lo = 3#3 := f'
  replace s' : rs1 lo = 28 := s'
  have one : step load hi m = some ⟨pc.bv + 4#64,m.set 28 (pc.bv + immU hi)⟩ := by simp [step,o,d,start,writeReg]
  have two (m : Machine) (r : m.reg 28 = pc.bv + immU hi) : step load lo m = some ⟨m.pc + 4#64,m.set 28 (load slot.bv)⟩ := by
    simp [step,o',d',f',s',readReg,writeReg,r,← sum,BitVec.add_assoc]
  have three (m : Machine) : step load 0xe0367#32 m = some ⟨m.reg 28 &&& ~~~1#64,m.set 6 (m.pc + 4#64)⟩ := by
    have a : op 0xe0367#32 = 0x67#7 := by decide
    have b : funct3 0xe0367#32 = 0#3 := by decide
    have c : rd 0xe0367#32 = 6 := by decide
    have d : rs1 0xe0367#32 = 28 := by decide
    have e : immI 0xe0367#32 = 0#64 := by decide
    simp [step,a,b,c,d,e,readReg,writeReg]
  refine ⟨_,(fetch 0 2 (by decide) (by simp [start]) rfl one).trans
    ((fetch 1 1 (by decide) (by simp) rfl (two _ (by simp [Machine.set]))).trans
      ((fetch 2 0 (by decide) (by simp [BitVec.add_assoc]) rfl (three _)).trans rfl)),?_,?_,?_,?_⟩
  · simp [Machine.set]
  · simp [Machine.set]
  · simp [Machine.set,BitVec.add_assoc]
  · intro r a b; simp [Machine.set,a,b]

/-- A body at an even address within the reach of a pair gets a jump, and no other. -/
theorem thunk_jumps (pc target : Std.U64) (even_ : pc.val % 2 = 0) : ∃ r, code.thunk pc target = ok r ∧
    if target.val % 2 = 0 ∧ Pair (delta pc target) then
      ∃ v, r = .Ok v ∧ v.val.length = 8 ∧ Jumps (words v.val) pc target
    else ∃ message, r = .Err message := by
  have parity : (delta pc target &&& 1#64 = 0#64) ↔ target.val % 2 = 0 := by
    rw [even,delta,BitVec.toNat_sub]
    have := pc.bv.isLt
    change pc.bv.toNat % 2 = 0 at even_
    change _ ↔ target.bv.toNat % 2 = 0
    omega
  have kept : core.option.Option.filter code.thunk.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I64Bool
      (if Pair (delta pc target) then some ⟨delta pc target⟩ else none) () =
      ok (if target.val % 2 = 0 ∧ Pair (delta pc target) then some ⟨delta pc target⟩ else none) := by
    have test : (⟨delta pc target⟩ &&& 1#i64 = (0#i64 : Std.I64)) ↔ target.val % 2 = 0 := by
      rw [← parity]; exact IScalar.eq_equiv_bv_eq _ _
    by_cases fits : Pair (delta pc target) <;> by_cases e : target.val % 2 = 0 <;>
      simp [core.option.Option.filter,code.thunk.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I64Bool.call_once,
        lift,fits,e,test]
  by_cases both : target.val % 2 = 0 ∧ Pair (delta pc target)
  · simp only [ite_eq_left both] at kept ⊢
    have shift : (1#i64 <<< 20#i32 : Result Std.I64) = ok 1048576#i64 := rfl
    have shift' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := rfl
    have minus : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := rfl
    have least : massert (¬(1048576#i64 = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
    have odd : massert ((IScalar.hcast .U32 20#i32 : Std.U32) < 64#u32) = ok () := Straight.holds _ (by decide)
    have in_ : core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
        ⟨(-1048576)#i64,1048576#i64⟩ ⟨delta pc target⟩ = ok (decide (Near (delta pc target))) := within ..
    by_cases near : Near (delta pc target)
    · have reaches : RiscvBranch.Reaches 20 (⟨delta pc target⟩ : Std.I64).val := by
        refine ⟨?_,near⟩
        have := (even _).mp (parity.mpr both.1)
        change (delta pc target).toInt % 2 = 0
        rw [BitVec.toInt_eq_toNat_cond]
        split <;> omega
      obtain ⟨w,made,field,kept'⟩ := RiscvBranch.set_jal_field 0x6f#u32 _ reaches
      replace made : bald_elf_replace_reloc_riscv64.bald_riscv_encoding.set_jal 0x6f#u32 ⟨delta pc target⟩ = ok w := made
      obtain ⟨v,run,is⟩ := emitted (Array.to_slice (Array.make 2#usize [w,0#u32]))
        (by simp [Array.to_slice,Array.make]; scalar_tac)
      replace is : v.val = bytes [w,0#u32] := by simpa [Array.to_slice,Array.make] using is
      refine ⟨.Ok v,?_,v,rfl,by rw [is,bytes_length]; rfl,?_⟩
      · simp only [code.thunk,distance_ok,kept,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
          shift,shift',minus,lift,least,odd,in_,near,decide_true,ite_true,made,run]
      · rw [is,words_bytes]
        intro load m start
        obtain ⟨o,d⟩ := upper_fields (w := w.bv) (k := 0x6f#32) kept'
        replace o : op w.bv = 0x6f#7 := o
        replace d : rd w.bv = 0 := d
        have imm : immJ w.bv = delta pc target := by
          apply BitVec.eq_of_toInt_eq
          rw [immJ,BitVec.toInt_signExtend_of_le (by decide)]
          exact field
        refine ⟨1,_,by decide,(fetch 0 0 (by decide) (by simp [start]) rfl (m' := ⟨target.bv,m.reg⟩) ?_).trans rfl,rfl,
          fun _ _ => rfl,fun _ => rfl⟩
        simp [step,o,d,imm,start,writeReg,reached]
    · obtain ⟨hi,lo,a,b,sum,h,l⟩ := pair _ both.2 0xe0067#u32
      obtain ⟨v,run,is⟩ := emitted (Array.to_slice (Array.make 2#usize [hi,lo]))
        (by simp [Array.to_slice,Array.make]; scalar_tac)
      replace is : v.val = bytes [hi,lo] := by simpa [Array.to_slice,Array.make] using is
      refine ⟨.Ok v,?_,v,rfl,by rw [is,bytes_length]; rfl,?_⟩
      · simp only [code.thunk,distance_ok,kept,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
          shift,shift',minus,lift,least,odd,in_,near,decide_false,Bool.false_eq_true,ite_false,a,b,run]
      · rw [is,words_bytes]
        intro load m start
        obtain ⟨o,d⟩ := upper_fields h
        obtain ⟨o',d',f',s'⟩ := fields l
        replace o : op hi.bv = 0x17#7 := o
        replace d : rd hi.bv = 28 := d
        replace o' : op lo.bv = 0x67#7 := o'
        replace d' : rd lo.bv = 0 := d'
        replace f' : funct3 lo.bv = 0#3 := f'
        replace s' : rs1 lo.bv = 28 := s'
        have one : step load hi.bv m = some ⟨pc.bv + 4#64,m.set 28 (pc.bv + immU hi.bv)⟩ := by simp [step,o,d,start,writeReg]
        have two : step load lo.bv ⟨pc.bv + 4#64,m.set 28 (pc.bv + immU hi.bv)⟩ = some ⟨target.bv,m.set 28 (pc.bv + immU hi.bv)⟩ := by
          have whole : pc.bv + immU hi.bv + immI lo.bv = target.bv := by rw [BitVec.add_assoc,sum]; exact reached ..
          have clear : target.bv &&& ~~~1#64 = target.bv := aligned both.1
          simp only [step,o',d',f',s',readReg,writeReg,Machine.set]
          simp [whole]
          exact clear
        refine ⟨2,_,le_rfl,(fetch 0 1 (by decide) (by simp [start]) rfl one).trans
          ((fetch 1 0 (by decide) (by simp) rfl two).trans rfl),rfl,fun r ne => by simp [Machine.set,ne],fun n => absurd n near⟩
  · simp only [ite_eq_right both] at kept ⊢
    simp [code.thunk,distance_ok,kept,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,MessageText.owned]

/-- A linkage entry that jumps through a slot: `auipc t3`, `ld t3` from `t3`, then `jalr t1, t3` with no offset. -/
def Entry : List (BitVec 32) → Prop
  | a :: b :: c :: _ => (op a = 0x17#7 ∧ rd a = 28) ∧ (op b = 0x03#7 ∧ funct3 b = 3#3 ∧ rd b = 28 ∧ rs1 b = 28) ∧
      op c = 0x67#7 ∧ funct3 c = 0#3 ∧ rd c = 6 ∧ rs1 c = 28 ∧ immI c = 0#64
  | _ => False

/-- The slot is determined by what the code does. -/
theorem one_slot {code : List (BitVec 32)} {pc a b : Std.U64} (x : Calls code pc a) (y : Calls code pc b) : a = b := by
  obtain ⟨m,r,_,s,_⟩ := x id ⟨pc.bv,fun _ => 0#64⟩ rfl
  obtain ⟨m',r',_,s',_⟩ := y id ⟨pc.bv,fun _ => 0#64⟩ rfl
  rw [r] at r'
  cases r'
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (s.symm.trans s')

private theorem sixteen (l : List Std.U8) (h : l.length = 16) : ∃ a b c d e f g h i j k m n o p q,
    l = [a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q] :=
  match l, h with
  | [a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q], _ => ⟨a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q,rfl⟩

private theorem loaded (entry : Array Std.U8 16#usize) (l : List Std.U8) (all : entry.val = l) (k : Std.Usize) (a b c d : Std.U8)
    (room : k.val + 3 < 16) (w : l[k.val]? = some a) (x : l[k.val+1]? = some b) (y : l[k.val+2]? = some c)
    (z : l[k.val+3]? = some d) : code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry k =
      ok (core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,d])) := by
  subst all
  have at_ (k : Std.Usize) (v : Std.U8) (h : entry.val[k.val]? = some v) : Array.index_usize entry k = ok v := by
    unfold Array.index_usize
    rw [show entry[k]? = some v from h]
  obtain ⟨k1,a1,b1,v1⟩ := Straight.plusSize k 1#usize (by scalar_tac)
  obtain ⟨k2,a2,b2,v2⟩ := Straight.plusSize k 2#usize (by scalar_tac)
  obtain ⟨k3,a3,b3,v3⟩ := Straight.plusSize k 3#usize (by scalar_tac)
  simp only [code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call,a1,b1,a2,b2,a3,b3,lift,bind_ok,
    at_ _ _ w,at_ k1 b (by rw [v1]; exact x),at_ k2 c (by rw [v2]; exact y),at_ k3 d (by rw [v3]; exact z)]

private theorem fetched (entry : Array Std.U8 16#usize) : ∃ x y z w : Std.U32,
    words entry.val = [x.bv,y.bv,z.bv,w.bv] ∧
    code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 0#usize = ok x ∧
    code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 4#usize = ok y ∧
    code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 8#usize = ok z := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,m,n,o,p,q,all⟩ := sixteen entry.val entry.property
  refine ⟨core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,d]),core.num.U32.from_le_bytes (Array.make 4#usize [e,f,g,h]),
    core.num.U32.from_le_bytes (Array.make 4#usize [i,j,k,m]),core.num.U32.from_le_bytes (Array.make 4#usize [n,o,p,q]),
    ?_,loaded _ _ all _ _ _ _ _ (by decide) rfl rfl rfl rfl,loaded _ _ all _ _ _ _ _ (by decide) rfl rfl rfl rfl,
    loaded _ _ all _ _ _ _ _ (by decide) rfl rfl rfl rfl⟩
  rw [all]; simp only [words,joined]

private theorem bit {w : BitVec 32} {n s : Nat} {v : BitVec n} (h : w.extractLsb' s n = v) (i : Nat) (lt : i < n) :
    w.getLsbD (s + i) = v.getLsbD i := by
  subst h; simp [BitVec.getLsbD_extractLsb',lt]

private theorem register {w : BitVec 32} {s : Nat} {v : Nat} (h : (w.extractLsb' s 5).toNat = v) :
    w.extractLsb' s 5 = BitVec.ofNat 5 v := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- The masks test the opcode and every register of the entry. -/
private theorem masks (a b c : BitVec 32) :
    (a &&& 0xfff#32 = 0xe17#32 ↔ op a = 0x17#7 ∧ rd a = 28) ∧
    (b &&& 0xfffff#32 = 0xe3e03#32 ↔ op b = 0x03#7 ∧ funct3 b = 3#3 ∧ rd b = 28 ∧ rs1 b = 28) ∧
    (c = 0xe0367#32 ↔ op c = 0x67#7 ∧ funct3 c = 0#3 ∧ rd c = 6 ∧ rs1 c = 28 ∧ immI c = 0#64) := by
  refine ⟨⟨fun h => upper_fields h,?_⟩,⟨fun h => ?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨o,d⟩
    have o := bit o
    have d := bit (register d)
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rcases Nat.lt_or_ge k 7 with l | l
    · have := o k l; simp only [Nat.zero_add] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 12 with l' | l'
    · have := d (k - 7) (by omega)
      rw [Nat.add_sub_cancel' l] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    · interval_cases k <;> simp
  · obtain ⟨x,y,z,w⟩ := fields h
    exact ⟨x,z,y,w⟩
  · rintro ⟨o,f,d,s⟩
    have o := bit o
    have f := bit f
    have d := bit (register d)
    have s := bit (register s)
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rcases Nat.lt_or_ge k 7 with l | l
    · have := o k l; simp only [Nat.zero_add] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 12 with l' | l'
    · have := d (k - 7) (by omega)
      rw [Nat.add_sub_cancel' l] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 15 with m | m
    · have := f (k - 12) (by omega)
      rw [Nat.add_sub_cancel' l'] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 20 with m' | m'
    · have := s (k - 15) (by omega)
      rw [Nat.add_sub_cancel' m] at this
      rw [BitVec.getLsbD_and,this]; interval_cases k <;> rfl
    · interval_cases k <;> simp
  · rintro rfl; decide
  · rintro ⟨o,f,d,s,z⟩
    have o := bit o
    have f := bit f
    have d := bit (register d)
    have s := bit (register s)
    have z (i : Nat) (lt : i < 12) : c.getLsbD (20 + i) = false := by
      have := congrArg (BitVec.getLsbD · i) z
      simp only [immI,BitVec.getLsbD_signExtend,BitVec.getLsbD_extractLsb',lt,show i < 64 by omega] at this
      simpa using this
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rcases Nat.lt_or_ge k 7 with l | l
    · have := o k l; simp only [Nat.zero_add] at this
      rw [this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 12 with l' | l'
    · have := d (k - 7) (by omega)
      rw [Nat.add_sub_cancel' l] at this
      rw [this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 15 with m | m
    · have := f (k - 12) (by omega)
      rw [Nat.add_sub_cancel' l'] at this
      rw [this]; interval_cases k <;> rfl
    rcases Nat.lt_or_ge k 20 with m' | m'
    · have := s (k - 15) (by omega)
      rw [Nat.add_sub_cancel' m] at this
      rw [this]; interval_cases k <;> rfl
    · have := z (k - 20) (by omega)
      rw [Nat.add_sub_cancel' m'] at this
      rw [this]; interval_cases k <;> rfl

/-- The slot is at the entry's address and the two immediates, both signed. -/
theorem slot_read (entry : Array Std.U8 16#usize) (z x y : Std.U32) (at_ : Std.U64)
    (first : code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 0#usize = ok x)
    (second : code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 4#usize = ok y)
    (third : code.entry_slot.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call entry 8#usize = ok z)
    (a : x &&& 4095#u32 = 3607#u32) (b : y &&& 1048575#u32 = 933379#u32) (c : z = 918375#u32) :
    code.entry_slot entry at_ = ok (some ⟨at_.bv + (immU x.bv + immI y.bv)⟩) := by
  have shift : (UScalar.hcast .I32 y : Std.I32) >>> 20#i32 = ok ⟨(y.bv.setWidth 32).sshiftRight 20⟩ :=
    Straight.sar _ _ (by decide)
  have shift' : Std.I32.wrapping_shr (UScalar.hcast .I32 y) (IScalar.hcast .U32 20#i32) = ⟨(y.bv.setWidth 32).sshiftRight 20⟩ :=
    Straight.shrI32 _ _ (by decide)
  simp only [code.entry_slot,first,second,third,bind_ok,lift,a,b,c,shift,shift',bne_self_eq_false,Bool.false_eq_true,ite_false]
  refine congrArg (fun v => ok (some v)) ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
  have high : (⟨(x &&& 4294963200#u32).bv.setWidth 32⟩ : Std.I32).bv.signExtend 64 = immU x.bv := by
    change ((x.bv &&& 4294963200#32).setWidth 32).signExtend 64 = _
    rw [BitVec.setWidth_eq]; rfl
  have low : ((y.bv.setWidth 32).sshiftRight 20).signExtend 64 = immI y.bv := by
    rw [BitVec.setWidth_eq,immI]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.getLsbD_extractLsb',BitVec.msb_eq_getLsbD_last]
    interval_cases k <;> simp
  rw [← high,← low]
  change at_.bv + BitVec.signExtend 64 (BitVec.signExtend 64 _ + BitVec.signExtend 64 _) = _
  rw [BitVec.signExtend_eq]
  rfl

/-- An entry is read exactly if it has the form that a link gives it, and the slot is the one it loads. -/
theorem entry_slot_exact (entry : Array Std.U8 16#usize) (pc : Std.U64) :
    (Entry (words entry.val) → ∃ slot, code.entry_slot entry pc = ok (some slot) ∧ Calls (words entry.val) pc slot) ∧
    (¬Entry (words entry.val) → code.entry_slot entry pc = ok none) := by
  obtain ⟨x,y,z,w,all,first,second,third⟩ := fetched entry
  obtain ⟨p,q,r⟩ := masks x.bv y.bv z.bv
  have p' : (x &&& 4095#u32 = 3607#u32) ↔ x.bv &&& 0xfff#32 = 0xe17#32 := UScalar.eq_equiv_bv_eq _ _
  have q' : (y &&& 1048575#u32 = 933379#u32) ↔ y.bv &&& 0xfffff#32 = 0xe3e03#32 := UScalar.eq_equiv_bv_eq _ _
  have r' : (z = 918375#u32) ↔ z.bv = 0xe0367#32 := UScalar.eq_equiv_bv_eq _ _
  have form : Entry (words entry.val) ↔ x &&& 4095#u32 = 3607#u32 ∧ y &&& 1048575#u32 = 933379#u32 ∧ z = 918375#u32 := by
    rw [all,p',q',r',p,q,r]; rfl
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := form.mp h
    refine ⟨⟨pc.bv + (immU x.bv + immI y.bv)⟩,slot_read entry z x y pc first second third a b c,?_⟩
    rw [all,r'.mp c]
    exact calls pc _ x.bv y.bv _ (p'.mp a) (q'.mp b) rfl
  · intro h
    rw [form] at h
    simp only [code.entry_slot,first,second,third,bind_ok,lift,bne_iff_ne,ne_eq,ite_not]
    by_cases a : x &&& 4095#u32 = 3607#u32 <;> by_cases b : y &&& 1048575#u32 = 933379#u32 <;>
      by_cases c : z = 918375#u32 <;> simp_all

/-- A stub is made for any slot within the reach of a pair, and no other. It is a linkage entry, read back as the same slot. -/
theorem stub_calls (pc slot : Std.U64) : ∃ r, code.stub pc slot = ok r ∧
    if Pair (delta pc slot) then ∃ v, r = .Ok v ∧ v.val.length = 16 ∧ Calls (words v.val) pc slot ∧
      ∀ entry : Array Std.U8 16#usize, entry.val = v.val → code.entry_slot entry pc = ok (some slot)
    else ∃ message, r = .Err message := by
  by_cases fits : Pair (delta pc slot)
  · obtain ⟨hi,lo,a,b,sum,h,l⟩ := pair _ fits 0xe3e03#u32
    obtain ⟨v,run,is⟩ := emitted (Array.to_slice (Array.make 4#usize [hi,lo,0xe0367#u32,0x13#u32]))
      (by simp [Array.to_slice,Array.make]; scalar_tac)
    replace is : v.val = bytes [hi,lo,0xe0367#u32,0x13#u32] := by simpa [Array.to_slice,Array.make] using is
    refine ⟨.Ok v,?_,?_⟩
    · simp only [code.stub,distance_ok,fits,ite_true,bind_ok,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,a,b,lift,run]
    · rw [ite_eq_left fits]
      have jumps : Calls (words v.val) pc slot := by
        rw [is,words_bytes]
        exact calls pc slot hi.bv lo.bv _ h l (by rw [sum]; exact reached ..)
      refine ⟨v,rfl,by rw [is,bytes_length]; rfl,jumps,fun entry same => ?_⟩
      obtain ⟨p,q,r⟩ := masks hi.bv lo.bv 0xe0367#32
      have form : Entry (words entry.val) := by
        rw [same,is,words_bytes]; exact ⟨p.mp h,q.mp l,r.mp rfl⟩
      obtain ⟨read,run',jumps'⟩ := (entry_slot_exact entry pc).1 form
      rw [same] at jumps'
      rw [run',one_slot jumps' jumps]
  · simp [code.stub,distance_ok,fits,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,MessageText.owned]

#print axioms stub_calls
#print axioms thunk_jumps
#print axioms entry_slot_exact

end RiscvPatchCode

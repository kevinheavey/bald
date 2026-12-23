import DelayStore
import Straight

/-! The ARM64 instructions of delay imports are what the reference linker
makes of the same instructions with empty fields. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target low insert bits)
open PeParts DelayStore
namespace DelayArm64
set_option linter.unusedSimpArgs false

/-- The rules of IMAGE_REL_ARM64_PAGEBASE_REL21, PAGEOFFSET_12A and BRANCH26. -/
def page : Rule := ⟨.page,.adr⟩
def offset : Rule := ⟨.pageOffset,.add⟩
def branch : Rule := ⟨.relative 0,.branch26⟩

/-- `adrp xN, 0` and `add xN, xN, 0`. -/
def adrp (register : Nat) : Nat := 0x90000000+register
def add (register : Nat) : Nat := 0x91000000+register*33

theorem or_add {x y : BitVec 32} (h : x &&& y = 0) : (x ||| y).toNat = x.toNat+y.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h,BitVec.toNat_add_of_and_eq_zero h]

theorem low_word (v : Std.I64) : (v.bv.setWidth 32).toNat%2^21 = low 21 v.val := by
  change _ = (v.bv.toInt%((2^21 : Nat) : Int)).toNat
  have := v.bv.isLt
  change v.bv.toNat < 2^64 at this
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  split_ifs
  · change _%2^32%2^21 = ((v.bv.toNat : Int)%_).toNat; omega
  · change _%2^32%2^21 = (((v.bv.toNat : Int)-((2^64 : Nat) : Int))%_).toNat; omega

theorem adr_word (word : Std.U32) (v : Std.I64) (plain : word.bv &&& 0x9f00001f#32 = word.bv)
    (mid : bits word.val 5 19 = 0) (top : bits word.val 29 2 = 0) :
    ∃ r, bald_aarch64_encoding.patch_adr word v = ok r ∧
      r.val = insert (insert word.val 5 19 (low 21 v.val/4)) 29 2 (low 21 v.val%4) := by
  have rest (k : Nat) (h : k < 32) (h' : (0x9f00001f#32).getLsbD k = false) : word.bv.getLsbD k = false := by
    rw [← plain,BitVec.getLsbD_and,h',Bool.and_false]
  refine ⟨⟨(word.bv ||| ((v.bv.setWidth 32 &&& 3#32) <<< 29)) ||| (((v.bv.setWidth 32 >>> 2) &&& 0x7ffff#32) <<< 5)⟩,?_,?_⟩
  · have same : word &&& 0x9f00001f#u32 = word := (UScalar.eq_equiv_bv_eq _ _).mpr plain
    have cut : IScalar.hcast .U32 v = ⟨v.bv.setWidth 32⟩ := (UScalar.eq_equiv_bv_eq _ _).mpr
      (BitVec.signExtend_eq_setWidth_of_le _ (by decide))
    straight [bald_aarch64_encoding.patch_adr,same,cut]
  · change (_ ||| _ : BitVec 32).toNat = _
    rw [or_add,or_add]
    · rw [← low_word]
      have a : ((v.bv.setWidth 32 &&& 3#32) <<< 29).toNat = (v.bv.setWidth 32).toNat%4*2^29 := by
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_and,show (3#32).toNat = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
        omega
      have b : (((v.bv.setWidth 32 >>> 2) &&& 0x7ffff#32) <<< 5).toNat = (v.bv.setWidth 32).toNat/4%2^19*2^5 := by
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_and,show (0x7ffff#32).toNat = 2^19-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
        omega
      rw [a,b]
      change word.val+_+_ = _
      unfold PeLink.Reloc.insert bits at *
      generalize (v.bv.setWidth 32).toNat = x
      generalize word.val = w at *
      omega
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have := rest k hk
      interval_cases k <;> simp_all
theorem add_word (word x : Std.U32) (plain : word.bv &&& 0xffc003ff#32 = word.bv) (mid : bits word.val 10 12 = 0) :
    ∃ r, bald_aarch64_encoding.patch_field word 10#u32 12#u32 x = ok r ∧ r.val = insert word.val 10 12 (x.val%4096) := by
  have mask : UScalar.cast .U32 (Std.U64.wrapping_sub (Std.U64.wrapping_shl 1#u64 12#u32) 1#u64) = 4095#u32 := by decide
  have room : 32#u32 - 12#u32 = ok 20#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
  have one : 1#u64 <<< 12#u32 = ok 4096#u64 := by rw [Straight.shlBy _ _ (by decide)]; rfl
  have less : 4096#u64 - 1#u64 = ok 4095#u64 := by rw [Straight.sub _ _ (by decide)]; rfl
  have cut : UScalar.cast .U32 4095#u64 = 4095#u32 := by decide
  refine ⟨⟨(word.bv &&& ~~~(4095#32 <<< 10)) ||| ((x.bv &&& 4095#32) <<< 10)⟩,?_,?_⟩
  · straight [bald_aarch64_encoding.patch_field,mask,room,one,less,cut,Straight.shlBy]
  · change (_ ||| _ : BitVec 32).toNat = _
    rw [show ~~~(4095#32 <<< 10) = 0xffc003ff#32 by decide,plain,or_add]
    · rw [BitVec.toNat_shiftLeft,BitVec.toNat_and,show (4095#32).toNat = 2^12-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq]
      change word.val+x.val%_*_%_ = _
      unfold PeLink.Reloc.insert bits at *
      omega
    · rw [← plain]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp

theorem branch_word (x : Std.U32) :
    ∃ r, bald_aarch64_encoding.patch_field 0x14000000#u32 0#u32 26#u32 x = ok r ∧ r.val = 0x14000000+x.val%2^26 := by
  have mask : UScalar.cast .U32 (Std.U64.wrapping_sub (Std.U64.wrapping_shl 1#u64 26#u32) 1#u64) = 0x3ffffff#u32 := by decide
  have room : 32#u32 - 26#u32 = ok 6#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
  have one : 1#u64 <<< 26#u32 = ok 0x4000000#u64 := by rw [Straight.shlBy _ _ (by decide)]; rfl
  have less : 0x4000000#u64 - 1#u64 = ok 0x3ffffff#u64 := by rw [Straight.sub _ _ (by decide)]; rfl
  have cut : UScalar.cast .U32 0x3ffffff#u64 = 0x3ffffff#u32 := by decide
  refine ⟨⟨0x14000000#32 ||| (x.bv &&& 0x3ffffff#32)⟩,?_,?_⟩
  · straight [bald_aarch64_encoding.patch_field,mask,room,one,less,cut,Straight.shlBy]
    refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
    change (0x14000000#32 &&& ~~~(0x3ffffff#32 <<< 0)) ||| ((x.bv &&& 0x3ffffff#32) <<< 0) = _
    rw [BitVec.shiftLeft_zero,show 0x14000000#32 &&& ~~~0x3ffffff#32 = 0x14000000#32 by decide,BitVec.shiftLeft_zero]
  · change (_ ||| _ : BitVec 32).toNat = _
    rw [or_add]
    · rw [BitVec.toNat_and,show (0x3ffffff#32).toNat = 2^26-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp

/-- `adrp` and `add` at `place`, which take the address `target`. -/
def pairParts (k place target register : Nat) : List Part :=
  [at_ k (leBytes 4 (filled page place target (adrp register))),
    at_ (k+4) (leBytes 4 (filled offset (place+4) target (add register)))]

def PairFills (place target register : Nat) : Prop :=
  Fills page place target (adrp register) ∧ Fills offset (place+4) target (add register)

theorem contains (a b x : Std.I64) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 ⟨a,b⟩ x =
      ok (decide (a.val ≤ x.val ∧ x.val < b.val)) := by
  by_cases l : a.val ≤ x.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,
      IScalar.le_equiv,IScalar.lt_equiv,l]

theorem page_fills {place target register : Nat} (h : register < 32) (low_ : target < 2^63)
    (inside : -2^20 ≤ (target/4096 : Nat)-((place/4096 : Nat) : Int) ∧ (target/4096 : Nat)-((place/4096 : Nat) : Int) < 2^20) :
    Fills page place target (adrp register) ∧ filled page place target (adrp register) =
      PeLink.Reloc.insert (PeLink.Reloc.insert (adrp register) 5 19 (low 21 ((target/4096 : Nat)-((place/4096 : Nat) : Int))/4)) 29 2
        (low 21 ((target/4096 : Nat)-((place/4096 : Nat) : Int))%4) := by
  have sign : Int.bmod (target : Int) (2^64) = target := by simp only [Int.bmod_def]; split_ifs <;> omega
  have none : PeLink.Reloc.Field.read .adr (adrp register) = 0 := by interval_cases register <;> decide
  refine Fills.of (applied (v := (target/4096 : Nat)-((place/4096 : Nat) : Int)) ?_ ?_)
  · simp only [Rule.value,page,PeLink.Reloc.Formula.compute,none,sign]
    exact congrArg Except.ok (by push_cast; omega)
  · simp only [page,PeLink.Reloc.Field.write]
    rw [show decide _ = true from decide_eq_true inside]; rfl

theorem offset_fills {place target register : Nat} (h : register < 32) (low_ : target < 2^63) :
    Fills offset place target (add register) ∧ filled offset place target (add register) =
      PeLink.Reloc.insert (add register) 10 12 (target%4096) := by
  have sign : Int.bmod (target : Int) (2^64) = target := by simp only [Int.bmod_def]; split_ifs <;> omega
  have none : PeLink.Reloc.Field.read .add (add register) = 0 := by interval_cases register <;> decide
  refine Fills.of (applied (v := (target%4096 : Nat)) ?_ ?_)
  · simp only [Rule.value,offset,PeLink.Reloc.Formula.compute,none,sign]
    exact congrArg Except.ok (by push_cast; omega)
  · simp only [offset,PeLink.Reloc.Field.write]
    rw [show decide _ = true from decide_eq_true (by omega)]; rfl

theorem address_runs (buf : Slice Std.U8) (k rva target : Std.U64) (register : Std.U32)
    (h : register = 0#u32 ∨ register = 2#u32 ∨ register = 17#u32) (low_ : rva.val+k.val < 2^62) :
    Runs (arm64.address buf k rva target register) buf (pairParts k.val (rva.val+k.val) target.val register.val)
      (PairFills (rva.val+k.val) target.val register.val) := by
  have h' : register.val = 0 ∨ register.val = 2 ∨ register.val = 17 := by
    rcases h with rfl | rfl | rfl <;> simp
  unfold arm64.address
  sums rva k as p isp
  have shift (x : Std.U64) : ∃ y : Std.U64, x >>> 12#i32 = ok y ∧
      Std.U64.wrapping_shr x (IScalar.hcast .U32 12#i32) = y ∧ (UScalar.hcast .I64 y).val = (x.val/4096 : Nat) := by
    refine ⟨_,Straight.shr x 12#i32 (by decide),Straight.shrU64 x 12#i32 (by decide),?_⟩
    have hx : x.val < 2^64 := by scalar_tac
    have small : (x.bv >>> 12).toNat = x.val/4096 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    rw [UScalar.hcast_val_eq]
    change Int.bmod ((x.bv >>> 12).toNat : Int) (2^64) = _
    rw [small]
    simp only [Int.bmod_def]; split_ifs <;> omega
  obtain ⟨a,goa,wgoa,isa⟩ := shift target
  obtain ⟨b,gob,wgob,isb⟩ := shift p
  have hp : p.val/4096 < 2^52 := by have : p.val < 2^64 := by scalar_tac
                                    omega
  have ht : target.val < 2^64 := by scalar_tac
  obtain ⟨d,sub,wsub,isd⟩ := Straight.minusI64 (UScalar.hcast .I64 a) (UScalar.hcast .I64 b) (by omega) (by omega)
  have one : 1#i64 <<< 20#i32 = ok 1048576#i64 := by rw [Straight.sal _ _ (by decide)]; rfl
  have neg : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := by decide
  have pos : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := by decide
  have m1 : massert (¬ ((1048576#i64 : Std.I64) = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have m2 : massert (IScalar.hcast .U32 20#i32 < (64#u32 : Std.U32)) = ok () := Straight.holds _ (by decide)
  simp only [goa,gob,wgoa,wgob,bind_ok,lift,sub,wsub,one,neg,pos,m1,m2,contains]
  by_cases inside : ((-1048576)#i64 : Std.I64).val ≤ d.val ∧ d.val < (1048576#i64 : Std.I64).val
  swap
  · rw [show decide _ = false from decide_eq_false inside]
    exact Runs.stop _ _ _ rfl
  rw [show decide _ = true from decide_eq_true inside]
  have inside : -2^20 ≤ d.val ∧ d.val < 2^20 := inside
  rw [isa,isb,isp] at isd
  rw [isd] at inside
  have near : target.val < 2^63 := by omega
  obtain ⟨u,gou,isu⟩ := adr_word (2415919104#u32 ||| register) d (by rcases h with rfl | rfl | rfl <;> decide)
    (by rcases h with rfl | rfl | rfl <;> decide) (by rcases h with rfl | rfl | rfl <;> decide)
  obtain ⟨s,gos,wgos,iss⟩ : ∃ s, register <<< 5#i32 = ok s ∧
      Std.U32.wrapping_shl register (IScalar.hcast .U32 5#i32) = s ∧ (2432696320#u32 ||| s ||| register) = ⟨BitVec.ofNat 32 (add register.val)⟩ := by
    rcases h with rfl | rfl | rfl <;> exact ⟨_,Straight.shl _ _ (by decide),Straight.shlU32 _ _ (by decide),by decide⟩
  obtain ⟨v,gov,isv⟩ := add_word (2432696320#u32 ||| s ||| register) (UScalar.cast .U32 target)
    (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide) (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide)
  simp only [ite_true,gou,gos,wgos,gov,bind_ok]
  have first : u.val = filled page (rva.val+k.val) target.val (adrp register.val) := by
    rw [(page_fills (by omega) near inside).2,isu,isd]
    congr 2; rcases h with rfl | rfl | rfl <;> decide
  have second : v.val = filled offset (rva.val+k.val+4) target.val (add register.val) := by
    rw [(offset_fills (by omega) near).2,isv,iss,UScalar.cast_val_eq]
    congr 1
    · rcases h with rfl | rfl | rfl <;> decide
    · change target.val%2^32%4096 = _; omega
  steps (put_runs buf k (core.num.U32.to_le_bytes u).to_slice) as b1 len1 are1 fit1 fact1
  sums k 4#u64 as k' isk
  have isk : k'.val = k.val+4 := isk
  refine ((put_runs b1 k' _).next len1 are1 fit1 trivial).with ?_ (fun _ => ⟨(page_fills (by omega) near inside).1,(offset_fills (by omega) near).1⟩)
  rw [PeBytes.whole,PeBytes.whole,PeBytes.raw32,PeBytes.raw32,first,second,isk]; rfl

/-- A load thunk: x17 takes the address of the slot, and a branch reaches
the resolver. -/
def thunkParts (k place slot resolver : Nat) : List Part :=
  pairParts k place slot 17 ++ [at_ (k+8) (leBytes 4 (filled branch (place+8) resolver 0x14000000))]

def ThunkFills (place slot resolver : Nat) : Prop :=
  PairFills place slot 17 ∧ Fills branch (place+8) resolver 0x14000000

theorem branch_fills {place target : Nat} {v : Int} (is : Int.bmod (target : Int) (2^64)-place = v)
    (whole : v%4 = 0) (inside : -2^27 ≤ v ∧ v < 2^27) :
    Fills branch place target 0x14000000 ∧ filled branch place target 0x14000000 = 0x14000000+low 26 (v/4) := by
  refine Fills.of (applied (v := v) ?_ ?_)
  · simp only [Rule.value,branch,PeLink.Reloc.Formula.compute,show PeLink.Reloc.Field.read .branch26 0x14000000 = 0 by decide]
    exact congrArg Except.ok (by omega)
  · simp only [branch,PeLink.Reloc.Field.write,PeLink.Reloc.branch]
    rw [show decide _ = true from decide_eq_true whole,
      show decide (-((2^(26+1) : Nat) : Int) ≤ v ∧ v < ((2^(26+1) : Nat) : Int)) = true from decide_eq_true inside]
    have : low 26 (v/4) < 2^26 := by unfold low; omega
    refine congrArg Except.ok ?_
    unfold PeLink.Reloc.insert bits
    omega

theorem quarter (d : Std.I64) : ∃ y, d >>> 2#i32 = ok y ∧
    Std.I64.wrapping_shr d (IScalar.hcast .U32 2#i32) = y ∧ (IScalar.hcast .U32 y).val%2^26 = low 26 (d.val/4) := by
  refine ⟨_,Straight.sar d 2#i32 (by decide),Straight.shrI64 d 2#i32 (by decide),?_⟩
  have is : (d.bv.sshiftRight 2).toInt = d.val/4 := by
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  change ((d.bv.sshiftRight 2).signExtend 32).toNat%2^26 = _
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,← is]
  have := (d.bv.sshiftRight 2).isLt
  change _ < 2^64 at this
  change _ = (_%((2^26 : Nat) : Int)).toNat
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs
  all_goals omega

theorem multiple {d : Std.I64} (h : d &&& 3#i64 = 0#i64) : d.val%4 = 0 := by
  have h : d.bv &&& 3#64 = 0#64 := (IScalar.eq_equiv_bv_eq _ _).mp h
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_and,show (3#64).toNat = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at h
  change d.bv.toInt%4 = 0
  rw [BitVec.toInt_eq_toNat_cond]
  change _ = 0 at h
  split_ifs
  all_goals omega

theorem thunk_runs (buf : Slice Std.U8) (k rva slot resolver : Std.U64) (low_ : rva.val+k.val+12 < 2^62) :
    Runs (arm64.thunk buf k rva slot resolver) buf (thunkParts k.val (rva.val+k.val) slot.val resolver.val)
      (ThunkFills (rva.val+k.val) slot.val resolver.val) := by
  unfold arm64.thunk
  steps (address_runs buf k rva slot 17#u32 (by simp) (by omega)) as b1 len1 are1 fit1 fact1
  sums k 8#u64 as k' isk
  have isk : k'.val = k.val+8 := isk
  sums rva k' as p isp
  have dist := distance resolver p
  have hr : resolver.val < 2^64 := by scalar_tac
  have one : 1#i64 <<< 27#i32 = ok 134217728#i64 := by rw [Straight.sal _ _ (by decide)]; rfl
  have neg : Std.I64.wrapping_neg 134217728#i64 = (-134217728)#i64 := by decide
  have pos : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 27#i32) = 134217728#i64 := by decide
  have m1 : massert (¬ ((134217728#i64 : Std.I64) = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have m2 : massert (IScalar.hcast .U32 27#i32 < (64#u32 : Std.U32)) = ok () := Straight.holds _ (by decide)
  simp only [lift,bind_ok]
  generalize UScalar.hcast .I64 (core.num.U64.wrapping_sub resolver p) = d at dist
  by_cases whole : d &&& 3#i64 = 0#i64
  swap
  · rw [show ((d &&& 3#i64) != 0#i64) = true by simpa using whole]
    exact Runs.stop _ _ _ (by omega)
  rw [show ((d &&& 3#i64) != 0#i64) = false by simpa using whole]
  simp only [Bool.false_eq_true,ite_false,one,neg,pos,m1,m2,contains,bind_ok]
  by_cases inside : ((-134217728)#i64 : Std.I64).val ≤ d.val ∧ d.val < (134217728#i64 : Std.I64).val
  swap
  · rw [show decide _ = false from decide_eq_false inside]
    exact Runs.stop _ _ _ (by omega)
  rw [show decide _ = true from decide_eq_true inside]
  have inside : -2^27 ≤ d.val ∧ d.val < 2^27 := inside
  obtain ⟨y,goy,wgoy,isy⟩ := quarter d
  obtain ⟨w,gow,isw⟩ := branch_word (IScalar.hcast .U32 y)
  have wide : -2^31 ≤ d.val ∧ d.val < 2^31 := ⟨by omega,by omega⟩
  have apart := signed_apart hr (q := p.val) (by omega) (dist ▸ wide)
  have fills := branch_fills (place := p.val) (target := resolver.val) (v := d.val) (apart.symm.trans dist.symm) (multiple whole) inside
  simp only [ite_true,goy,wgoy,gow,bind_ok]
  refine ((put_runs b1 k' _).next len1 are1 fit1 fact1).with ?_ (fun h => ⟨h.1,?_⟩)
  · rw [PeBytes.whole,PeBytes.raw32,isw,isy,← fills.2,isk,isp,isk]; rfl
  · have := fills.1
    rw [isp,isk] at this; exact this

#print axioms address_runs

end DelayArm64

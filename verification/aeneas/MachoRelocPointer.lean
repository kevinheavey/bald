import MachoRelocNames

/-! Pointers: what a field of four or eight bytes holds afterwards. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form Output numberFits)
namespace MachoRelocPointer
open MachoRelocBytes MachoRelocNames
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E : Type} {find : Names N E} {names : N}

/-- Follow Rust's `?` and the borrow of the field through the generated code. -/
macro "follow" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := decide) only [$fs,*,lift,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch_mut,
    core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame,core.convert.FromSame.from,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,↓reduceIte,Straight.sal,Straight.holds,
    WideInts.window64,decide_true,decide_false,Bool.false_eq_true]
  try rfl))

/-- Bald has the reference's address modulo 2^64, or both refuse. -/
def Holds (x : core.result.Result Std.U64 (Failure E)) (place : CoreLink.Result Int) : Prop :=
  match place with
  | .ok t => ∃ v, x = .Ok v ∧ (v.val : Int) = t % 2 ^ 64
  | .error _ => ∃ e, x = .Err e

/-- A sum that Rust does not wrap. -/
def Sums (a b : Int) : Prop := -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63

private theorem plus (a b : Std.I64) (h : Sums a.val b.val) : (core.num.I64.wrapping_add a b).val = a.val + b.val := by
  obtain ⟨z,_,p,v⟩ := WideInts.plus64 a b rfl rfl h
  exact (congrArg IScalar.val p).trans v

theorem value_symbol {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {addend : Int}
    (sym : Symbol find names c i d reach addend) (ordinary : d.descriptor = false) {u : Std.U64}
    (run : find.address names = ok (.Ok u)) (stored explicit : Std.I64) (sum : Sums stored.val explicit.val) :
    ∃ x, pointer_value find stored u explicit names = ok x ∧ Holds x (c.place (.symbol i) (stored.val + explicit.val)) := by
  obtain ⟨t,v,placed,off,is⟩ := offset_is sym ordinary run (core.num.I64.wrapping_add stored explicit)
  rw [plus _ _ sum] at placed
  have zero : core.num.I64.wrapping_sub (core.num.I64.wrapping_add stored explicit) ⟨(0#u64 : Std.U64).bv⟩ =
      core.num.I64.wrapping_add stored explicit := by
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    change ((core.num.I64.wrapping_add stored explicit).bv : BitVec 64) - 0#64 = _
    simp
  refine ⟨.Ok v,?_,?_⟩
  · follow [pointer_value,sym.plain,core.num.U64.cast_signed,zero,off]
  · rw [placed]; exact ⟨v,rfl,is⟩

theorem value_section {c : Context} {i : Nat} {base : Std.U64} (sec : Section find names c i base) {u : Std.U64}
    (run : find.address names = ok (.Ok u)) (stored explicit : Std.I64) (sum : Sums stored.val explicit.val) :
    ∃ x, pointer_value find stored u explicit names = ok x ∧ Holds x (c.place (.section_ i) (stored.val + explicit.val)) := by
  have low : (base.val : Int) < 2 ^ 62 := by exact_mod_cast sec.low
  obtain ⟨z,p,p',vz⟩ := WideInts.plus (core.convert.num.FromI128I64.from stored) (core.convert.num.FromI128I64.from explicit)
    (a := stored.val) (b := explicit.val) (by simp) (by simp) (by unfold Sums at sum; omega)
  rcases sec.place with ⟨u',run',_,all⟩ | ⟨⟨e,no⟩,_⟩
  · cases once run run'
    obtain ⟨y,asked,is⟩ := all z
    rw [vz] at is
    cases there : c.inside i (stored.val + explicit.val) with
    | none =>
      rw [there] at is
      obtain ⟨e,rfl⟩ := is
      refine ⟨_,by follow [pointer_value,sec.named,p,p',asked],?_⟩
      simp only [Context.place,there]; exact ⟨_,rfl⟩
    | some b =>
      rw [there] at is
      obtain ⟨rfl,at_⟩ := is
      generalize a_is : core.num.I64.wrapping_sub (core.num.I64.wrapping_add stored explicit) ⟨base.bv⟩ = a
      have va : a.val % 2 ^ 64 = (stored.val + explicit.val - base.val) % 2 ^ 64 := by
        have big := small64 base
        have signed : (⟨base.bv⟩ : Std.I64).val = (base.val : Int) := by
          change (base.bv : BitVec 64).toInt = ((base.bv : BitVec 64).toNat : Int)
          have : ((base.bv : BitVec 64).toNat : Int) < 2 ^ 62 := low
          rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
        rw [← a_is]
        have e := core.num.I64.wrapping_sub_val_eq (core.num.I64.wrapping_add stored explicit) ⟨base.bv⟩
        rw [e,plus _ _ sum,signed]
        exact Int.bmod_emod
      have off : ∃ v, offset find u a names = ok v ∧ (v.val : Int) = ((u.val : Int) + a.val) % 2 ^ 64 := by
        by_cases h : a = 0#i64
        · subst h
          exact ⟨u,by simp only [offset,ite_true],by
            have := small64 u
            change _ = ((u.val : Int) + 0) % _; omega⟩
        · exact ⟨_,by simp only [offset,h,ite_false,sec.apart,bind_ok],wrapped _ _⟩
      obtain ⟨v,off,vv⟩ := off
      refine ⟨_,by follow [pointer_value,sec.named,p,p',asked,core.num.U64.cast_signed,a_is,off],?_⟩
      simp only [Context.place,there]
      refine ⟨v,rfl,?_⟩
      rw [vv,at_]; omega
  · cases once run no

/-! ### Fields -/

/-- The number `v` goes to the field, or the relocation is refused. -/
def Fills (out after : Slice Std.U8) (r : core.result.Result Unit (Failure E)) (p n : Nat) (x : CoreLink.Result Nat) : Prop :=
  match x with
  | .ok v => r = .Ok () ∧ p + n ≤ out.val.length ∧ Stored out after p n v
  | .error _ => ∃ e, r = .Err e

theorem mod64 (v : Std.U64) (t : Int) (h : (v.val : Int) = t % 2 ^ 64) : v.val = (BitVec.ofInt 64 t).toNat := by
  rw [BitVec.toNat_ofInt]
  have : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by norm_num
  rw [this,← h]; rfl

/-- Eight bytes hold any address. -/
theorem wide (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (eight : f.width = 8#usize) (room : f.at.val + 8 ≤ out.val.length)
    (place : CoreLink.Result Int)
    (value : ∀ s : Std.I64, s.val = (BitVec.ofNat 64 (word out.val f.at.val 8)).toInt →
      ∃ x, pointer_value find s u f.addend names = ok x ∧ Holds x place) :
    ∃ r after, pointer find out f u names = ok (r,after) ∧
      Fills out after r f.at.val 8 (place.map fun t => (BitVec.ofInt 64 t).toNat) := by
  obtain ⟨a,back,run,old,same,put⟩ := inside E 8#usize (n := 8) rfl out f.at room
  obtain ⟨x,asked,is⟩ := value _ (by rw [fromI64,old])
  cases place with
  | error _ =>
    obtain ⟨e,rfl⟩ := is
    exact ⟨_,_,by follow [pointer,eight,run,asked],_,rfl⟩
  | ok t =>
    obtain ⟨v,rfl,is⟩ := is
    refine ⟨_,_,by follow [pointer,eight,run,asked],rfl,room,?_⟩
    have := put (core.num.U64.to_le_bytes v)
    rwa [LeFields.value64,mod64 v t is] at this

/-- Four bytes hold an unsigned address or a negative constant. -/
theorem narrow (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (four : f.width = 4#usize) (room : f.at.val + 4 ≤ out.val.length)
    (place : CoreLink.Result Int) (near : ∀ t, place = .ok t → -2 ^ 63 ≤ t ∧ t < 2 ^ 63)
    (value : ∀ s : Std.I64, s.val = (BitVec.ofNat 32 (word out.val f.at.val 4)).toInt →
      ∃ x, pointer_value find s u f.addend names = ok x ∧ Holds x place) :
    ∃ r after, pointer find out f u names = ok (r,after) ∧
      Fills out after r f.at.val 4 (place >>= fun t =>
        if numberFits 4 t then .ok (BitVec.ofInt 32 t).toNat else .error "") := by
  obtain ⟨a,back,run,old,same,put⟩ := inside E 4#usize (n := 4) rfl out f.at room
  obtain ⟨x,asked,is⟩ := value (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a))
    (by rw [show (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = (core.num.I32.from_le_bytes a).val by simp,fromI32,old])
  have no : ¬f.width = 8#usize := by rw [four]; decide
  have yes : (f.width != 4#usize) = false := by rw [four]; decide
  cases place with
  | error _ =>
    obtain ⟨e,rfl⟩ := is
    exact ⟨_,_,by follow [pointer,no,yes,run,asked],_,rfl⟩
  | ok t =>
    obtain ⟨v,rfl,is⟩ := is
    obtain ⟨lo,hi⟩ := near t rfl
    have signed : (⟨v.bv⟩ : Std.I64).val = t := by
      change (v.bv : BitVec 64).toInt = t
      have : ((v.bv : BitVec 64).toNat : Int) = t % 2 ^ 64 := is
      rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
    have a1 : (Std.I64.wrapping_neg (Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 31#i32))).val = -2147483648 := by decide
    have a2 : (Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 32#i32)).val = 4294967296 := by decide
    have test : numberFits 4 t = decide (-2147483648 ≤ t ∧ t < 4294967296) := by simp [numberFits]
    change ∃ r after, _ ∧ Fills out after r f.at.val 4 (if numberFits 4 t then _ else _)
    rw [test]
    by_cases fits : -2147483648 ≤ t ∧ t < 4294967296
    · refine ⟨_,_,by follow [pointer,no,yes,run,asked,core.num.U64.cast_signed,a1,a2,signed,fits,and_self],?_⟩
      rw [ite_eq_left (by simpa using fits)]
      refine ⟨rfl,room,?_⟩
      have := put (core.num.U32.to_le_bytes (UScalar.cast .U32 v))
      rw [LeFields.value32] at this
      convert this using 1
      change _ = ((v.bv : BitVec 64).setWidth 32).toNat
      have : ((v.bv : BitVec 64).toNat : Int) = t % 2 ^ 64 := is
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofInt]
      omega
    · refine ⟨_,_,by follow [pointer,no,yes,run,asked,core.num.U64.cast_signed,a1,a2,signed,fits],?_⟩
      rw [ite_eq_right (by simpa using fits)]
      exact ⟨_,rfl⟩

/-- A number of `w` bytes, as the reference stores it. -/
def numbered (w : Nat) (t : Int) : CoreLink.Result Nat :=
  if numberFits w t then .ok (BitVec.ofInt (8 * w) t).toNat else .error ""

theorem bound_width {f : Fixup} (width : f.width.val = 4 ∨ f.width.val = 8) : pointer_width E f.width = ok (.Ok ()) := by
  rcases width with h | h
  · have : f.width = 4#usize := UScalar.eq_of_val_eq h
    simp [pointer_width,this]
  · have : f.width = 8#usize := UScalar.eq_of_val_eq h
    simp [pointer_width,this]

/-- The address in a field without a signature. -/
theorem pointer_is (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (width : f.width.val = 4 ∨ f.width.val = 8)
    (room : f.at.val + f.width.val ≤ out.val.length) (place : CoreLink.Result Int)
    (near : f.width.val = 4 → ∀ t, place = .ok t → -2 ^ 63 ≤ t ∧ t < 2 ^ 63)
    (value : ∀ s : Std.I64, s.val = (BitVec.ofNat (8 * f.width.val) (word out.val f.at.val f.width.val)).toInt →
      ∃ x, pointer_value find s u f.addend names = ok x ∧ Holds x place) :
    ∃ r after, pointer find out f u names = ok (r,after) ∧ Fills out after r f.at.val f.width.val (place >>= numbered f.width.val) := by
  rcases width with w | w
  · rw [w] at room value ⊢
    exact narrow out f u (UScalar.eq_of_val_eq w) room place (near w) value
  · rw [w] at room value ⊢
    obtain ⟨r,after,run,is⟩ := wide out f u (UScalar.eq_of_val_eq w) room place value
    refine ⟨r,after,run,?_⟩
    cases place <;> exact is

variable {c : Context} {s : Site} {f : Fixup} {pcrel : Bool} {target : MachoLink.Target} {out after : Slice Std.U8}
  {x : core.result.Result Unit (Failure E)} {stored : Nat}

/-- What the reference stores in place. -/
theorem stored_does (t : Int) (fills : Fills out after x f.at.val f.width.val (numbered f.width.val t)) :
    Does out after x (MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.number f.width.val) stored t false) := by
  have same : MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.number f.width.val) stored t false =
      ((Form.number f.width.val).write stored s.address t >>= fun w => .ok (.store [⟨f.at.val,f.width.val,w⟩])) := rfl
  rw [same]
  unfold numbered at fills
  cases h : numberFits f.width.val t with
  | false =>
    rw [h] at fills
    simp only [Form.write,h]
    exact fills
  | true =>
    rw [h] at fills
    obtain ⟨done,_,put⟩ := fills
    simp only [Form.write,h]
    exact ⟨done,(stores_one _ _ _ _).trans put⟩

/-- What dyld has to finish. The field holds the address, unless dyld looks it up. -/
theorem pointer_does (t : Int) (pointee : MachoLink.Reloc.Pointee) (auth : Option MachoLink.Auth) (eight : f.width.val = 8)
    (same : ∀ a, pointee = .here a → a = t) (fills : Fills out after x f.at.val f.width.val (numbered f.width.val t)) :
    Does out after x (.ok (.pointer ⟨f.at.val,pointee,auth⟩)) := by
  rw [eight] at fills
  obtain ⟨done,_,put⟩ := fills
  exact ⟨done,_,put,fun a h => by rw [same a h]⟩

/-- A field that dyld writes keeps its contents. -/
theorem bound_does (i : Nat) (addend : Int) (auth : Option MachoLink.Auth) (room : f.at.val + 8 ≤ out.val.length) :
    Does (E := E) out out (.Ok ()) (.ok (.pointer ⟨f.at.val,.bound i addend,auth⟩)) := by
  obtain ⟨a,back,_,_,same,put⟩ := inside E 8#usize (n := 8) rfl out f.at room
  exact ⟨rfl,Stub.unsigned a.val,by have := put a; rwa [same] at this,nofun⟩

/-- What to do with an address of this image or a constant. `signed` says that
the field asks for a signature. -/
theorem address_does {signed : Bool} (is : (c.arch == .arm64e && f.kind.val == 11) = signed) (whole : s.template = none)
    (t : Int) (narrow : f.width.val = 4 → c.slides = false) (width : f.width.val = 4 ∨ f.width.val = 8)
    (wide : signed = true → f.width.val = 8) (fills : Fills out after x f.at.val f.width.val (numbered f.width.val t)) :
    Does out after x (MachoLink.Reloc.emit c s (fixup f pcrel target) (bytes out.val) stored (.number f.width.val) (.address t false)) := by
  have apart : s.within t = none := by simp [Site.within,whole]
  unfold MachoLink.Reloc.emit
  change Does out after x (match s.within t with
    | some v => _
    | none => if c.slides || (c.arch == .arm64e && f.kind.val == 11) then _ else _)
  rw [apart,is]
  cases moves : (c.slides || signed) with
  | false => exact stored_does t fills
  | true =>
    have eight : f.width.val = 8 := by
      rcases width with w | w
      · have := narrow w
        rw [this,Bool.false_or] at moves
        exact wide moves
      · exact w
    have test : (f.width.val == 8) = true := beq_iff_eq.mpr eight
    dsimp only
    rw [ite_eq_left rfl,test]
    exact pointer_does t (.here t) _ eight (fun _ h => by cases h; rfl) fills

#print axioms value_symbol
#print axioms value_section
#print axioms narrow
#print axioms wide

end MachoRelocPointer

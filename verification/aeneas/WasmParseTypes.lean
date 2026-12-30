import WasmParseLists
import WasmParseValue

/-! Types of globals, memories and tables, and the offsets of data segments. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (ValType)
open WasmLink.Tables (valType)
open WasmValues (value)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem value_meets (r : Reader) : Meets r valType.get (Gives fun v w => value v = w ∧ Packed0 v) Fails (bald_wasm_value_types.read_value r) :=
  (value_reads r).meets

theorem mutability_get {b : ByteArray} {p q : Nat} {m : Bool} (h : WasmLink.Tables.mutability.get b p = .ok (m,q)) :
    ∃ c : UInt8, Get.byte b p = .ok (c,q) ∧ c.toNat ≤ 1 ∧ m = (c.toNat == 1) := by
  obtain ⟨c,q',h1,h⟩ := WasmLink.Parse.get_bind.1 h
  generalize found : List.lookup c [((0 : UInt8),false),(1,true)] = o at h
  cases o with
  | none => exact absurd h WasmLink.Parse.get_fail
  | some v =>
  obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
  refine ⟨c,h1,?_⟩
  simp only [List.lookup] at found
  split at found
  · rename_i e; cases found; rw [beq_iff_eq.mp e]; decide
  · split at found
    · rename_i e; cases found; rw [beq_iff_eq.mp e]; decide
    · cases found

theorem global_meets (r : Reader) : Meets r WasmLink.Tables.globalType.get (Gives fun v w => WasmValues.global v = w) Fails
    (bald_wasm_value_types.read_global r) := by
  unfold bald_wasm_value_types.read_global
  refine Meets.weaken (g := do
    let t ← valType.get
    let c ← Get.byte
    Get.check (c.toNat ≤ 1) ""
    return (⟨t,c.toNat == 1⟩ : WasmLink.GlobalType)) (good := Gives fun v w => WasmValues.global v = w) ?_ (fun w q h => ⟨w,?_,fun _ _ h => h⟩)
  · gets_last (value_meets r) with v r1 t same1 is1
    gets_last ((byte_reads r1).meets) with c r2 m same2 is2
    subst is2
    refine Meets.check fun small => ?_
    have small : c.val ≤ 1 := by simpa [byte_val] using small
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    refine Meets.as ?_ (ite_eq_right (by rw [show decide (c ≤ 1#u8) = true from decide_eq_true small]; simp))
    refine Meets.as ?_ (Straight.pass rfl _)
    have cv : (core.convert.num.FromU32U8.from c).val = c.val := core.convert.num.FromU32U8.from_val_eq c
    have s8 : 0 ≤ (8#i32).val ∧ (8#i32).toNat < 32 := by decide
    obtain ⟨y,shl,wshl,yv⟩ : ∃ y, core.convert.num.FromU32U8.from c <<< 8#i32 = ok y ∧
        Std.U32.wrapping_shl (core.convert.num.FromU32U8.from c) (IScalar.hcast .U32 8#i32) = y ∧ y.val = c.val * 256 := by
      refine ⟨_,Straight.shl _ 8#i32 s8,Straight.shlU32 _ 8#i32 s8,?_⟩
      change ((core.convert.num.FromU32U8.from c).bv <<< 8).toNat = _
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      change (core.convert.num.FromU32U8.from c).val * 2^8 % 2^32 = _
      rw [cv]; omega
    first
      | refine Meets.as ?_ (Straight.pass shl _)
      | refine Meets.as ?_ (Straight.pass (congrArg ok wshl) _)
    refine (Meets.pure (x := (.Ok (v ||| y),r2)) ⟨_,rfl,?_⟩).as (Straight.pass rfl _)
    obtain ⟨tv,packed,bit⟩ := is1
    -- The type has bit 8 clear.
    have sum : (v ||| y).val % 256 = v.val % 256 ∧ (v ||| y).val / 512 = v.val / 512 ∧ (v ||| y).val / 256 % 2 = c.val := by
      have join : (v ||| y).val = v.val ||| y.val := UScalar.val_or v y
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with z | o
      · rw [join,yv,z]; simp; exact bit
      · have : v.val ||| 256 = v.val + 256 := by
          have low : v.val % 256 < 2^8 := by omega
          have top : 256 + v.val % 256 < 2^9 := by omega
          have a := Nat.two_pow_add_eq_or_of_lt low 1
          have b := Nat.two_pow_add_eq_or_of_lt top (v.val / 512)
          have c := Nat.two_pow_add_eq_or_of_lt (show v.val % 256 < 2^9 by omega) (v.val / 512)
          have e : v.val = 2^9 * (v.val / 512) + v.val % 256 := by omega
          rw [Nat.mul_one] at a
          calc v.val ||| 256 = (2^9 * (v.val / 512) ||| v.val % 256) ||| 2^8 := by rw [← c,← e]; rfl
            _ = 2^9 * (v.val / 512) ||| (2^8 ||| v.val % 256) := by rw [Nat.or_assoc,Nat.or_comm (v.val % 256)]
            _ = 2^9 * (v.val / 512) + (256 + v.val % 256) := by rw [← a,b]
            _ = v.val + 256 := by omega
        rw [join,yv,o,Nat.one_mul,this]; omega
    unfold WasmValues.global value WasmValues.heap
    unfold value WasmValues.heap at tv
    rw [sum.1,sum.2.1,sum.2.2,tv,byte_val]
    congr 1
  · obtain ⟨⟨t,m⟩,_,h1,e0⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 e0
    obtain ⟨t',_,ht,h1⟩ := WasmLink.Parse.get_bind.1 h1
    obtain ⟨m',_,hm,h1⟩ := WasmLink.Parse.get_bind.1 h1
    obtain ⟨e1,rfl⟩ := WasmLink.Parse.get_pure.1 h1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
    obtain ⟨c,hc,small,rfl⟩ := mutability_get hm
    exact WasmLink.Parse.get_bind.2 ⟨_,_,ht,WasmLink.Parse.get_bind.2 ⟨c,_,hc,WasmLink.Parse.get_check.2 ⟨by simpa using small,rfl⟩⟩⟩

/-- An address that is a constant. -/
theorem offset_ok {b : ByteArray} {p q : Nat} {wide : Bool} {n : Int} (op : b[p]? = some (if wide then 0x42 else 0x41))
    (number : (Codec.signed (if wide then 64 else 32)).get b (p+1) = .ok (n,q)) (last : b[q]? = some 0x0b) :
    ∃ e, WasmLink.Tables.expr.get b p = .ok (e,q+1) := by
  have at_ : q < b.size := by
    by_contra h
    rw [getElem?_neg b q h] at last; cases last
  have after := WasmLink.Parse.signed_moves _ number
  have first : Get.byte b p = .ok (if wide then 0x42 else 0x41,p+1) := by
    have : p < b.size := by omega
    rw [getElem?_pos b p this] at op
    simp only [Get.byte,this,↓reduceDIte,Option.some.inj op]
  have one : WasmLink.Tables.constant.get b p = .ok (if wide then .i64 n else .i32 n,q) := by
    refine WasmLink.Parse.get_bind.2 ⟨_,_,first,?_⟩
    cases wide with
    | true => exact WasmLink.Parse.get_bind.2 ⟨n,q,number,rfl⟩
    | false => exact WasmLink.Parse.get_bind.2 ⟨n,q,number,rfl⟩
  obtain ⟨m,fuel⟩ : ∃ m, b.size-p = m+2 := ⟨b.size-p-2,by omega⟩
  have all : WasmLink.Tables.constants.get b p = .ok ([if wide then .i64 n else .i32 n],q+1) := by
    change WasmLink.Tables.getConstants (b.size-p) [] b p = _
    rw [fuel,WasmLink.Tables.getConstants]
    refine (ite_eq_right (by rw [op]; cases wide <;> decide)).trans ?_
    refine WasmLink.Parse.get_bind.2 ⟨_,_,one,?_⟩
    rw [WasmLink.Tables.getConstants]
    exact ite_eq_left last
  exact ⟨b.extract p (q+1),by change (match WasmLink.Tables.constants.get b p with | .ok (_,q) => _ | .error e => _) = _; rw [all]⟩

theorem byte_there {b : ByteArray} {p q : Nat} {c : UInt8} (h : Get.byte b p = .ok (c,q)) : b[p]? = some c ∧ q = p+1 := by
  unfold Get.byte at h
  split at h
  · cases h; exact ⟨getElem?_pos b p (by assumption),rfl⟩
  · cases h

theorem constant_reads (r : Reader) (wide : Bool) : Reads r (Codec.signed (if wide then 64 else 32)).get SameI64 (bald_wasm_object_sections.constant r wide) := by
  unfold bald_wasm_object_sections.constant
  cases wide with
  | true => exact i64_reads r
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine Does.map (i32_reads r) ?_ ?_
    · rintro _ r' w _ ⟨v,rfl,vw⟩
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,rfl,by rw [SameI64,← vw]; simp⟩
    · rintro _ ⟨e,s,rfl⟩
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩

theorem offset_reads (r : Reader) (wide : Bool) : Within r WasmLink.Tables.expr.get (fun _ _ => True) (bald_wasm_object_sections.data_offset r wide) := by
  unfold bald_wasm_object_sections.data_offset
  obtain ⟨x,run,⟨r1,_,same1,read1,c,rfl,rfl⟩ | ⟨-,e,s,rfl⟩⟩ := byte_reads r
  case inr => exact Within.no.as ((Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))
  refine Within.as ?_ ((Straight.pass run _).trans (Straight.pass rfl _))
  dsimp only
  obtain ⟨op,at1⟩ := byte_there read1
  have code : (if wide then ok 66#u8 else ok 65#u8 : Result Std.U8) = ok (if wide then 66#u8 else 65#u8) := by cases wide <;> rfl
  refine Within.as ?_ ((Straight.pass code _).trans (Straight.pass (not_ok _) _))
  by_cases same : c = if wide then 66#u8 else 65#u8
  case neg =>
    refine Within.as ?_ (ite_eq_left (by rw [decide_eq_false same]; rfl))
    refine Within.as (run := ok (.Err (),r1)) Within.no ?_
    exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)
  refine Within.as ?_ (ite_eq_right (by rw [decide_eq_true same]; simp))
  obtain ⟨x,run,⟨r2,n,same2,read2,v,rfl,-⟩ | ⟨-,e,s,rfl⟩⟩ := constant_reads r1 wide
  case inr => exact Within.no.as ((Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))
  refine Within.as ?_ ((Straight.pass run _).trans (Straight.pass rfl _))
  dsimp only
  obtain ⟨x,run,⟨r3,_,same3,read3,k,rfl,rfl⟩ | ⟨-,e,s,rfl⟩⟩ := byte_reads r2
  case inr => exact Within.no.as ((Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))
  refine Within.as ?_ ((Straight.pass run _).trans (Straight.pass rfl _))
  dsimp only
  refine Within.as ?_ (Straight.pass (not_ok _) _)
  by_cases last : k = 11#u8
  case neg =>
    refine Within.as ?_ (ite_eq_left (by rw [decide_eq_false last]; rfl))
    refine Within.as (run := ok (.Err (),r3)) Within.no ?_
    exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)
  refine Within.as ?_ (ite_eq_right (by rw [decide_eq_true last]; simp))
  obtain ⟨at3,r3v⟩ := byte_there read3
  rw [input,same1] at read2
  rw [input,same2,same1] at at3
  rw [(byte_there read1).2] at read2
  subst last
  obtain ⟨e,read⟩ := offset_ok (wide := wide) (op.trans (by rw [same]; cases wide <;> rfl)) read2 at3
  refine ⟨_,rfl,fun v r' h => ?_⟩
  cases h
  exact ⟨by rw [same3,same2,same1],e,by rw [r3v]; exact read,trivial⟩

theorem offset_meets (r : Reader) (wide : Bool) : Meets r WasmLink.Tables.expr.get (Gives fun _ _ => True) Fails (bald_wasm_object_sections.data_offset r wide) :=
  (offset_reads r wide).meets

/-- A number of one byte. -/
theorem short_number {b : ByteArray} {p q : Nat} {c : UInt8} (h : Get.byte b p = .ok (c,q)) (small : c.toNat < 128) :
    Codec.u32.get b p = .ok (c.toNat,q) := by
  change CoreLink.getUnsigned 32 b p = _
  unfold CoreLink.getUnsigned
  refine WasmLink.Parse.get_bind.2 ⟨c,q,h,?_⟩
  simp only [small,ite_true]
  exact WasmLink.Parse.get_check.2 ⟨by simp; omega,rfl⟩

/-- The first byte of some limits. Bald reads it as a longer number. -/
def flags16 : Get UInt8 := do
  let c ← Get.byte
  Get.check (c.toNat < 16) ""
  return c

theorem flags_meets (r : Reader) : Meets r flags16 (Gives fun v c => v.val = c.toNat ∧ c.toNat < 16) Fails (bald_wasm_binary.binary.Reader.u32 r) := by
  intro w q read
  obtain ⟨c,q',h,h1⟩ := WasmLink.Parse.get_bind.1 read
  obtain ⟨small,h1⟩ := WasmLink.Parse.get_check.1 h1
  obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h1
  have small : c.toNat < 16 := by simpa using small
  obtain ⟨x,run,⟨r',same,at_,v,e,is⟩ | no⟩ := (u32_reads r).meets _ _ (short_number h (by omega))
  · exact ⟨x,run,.inl ⟨r',same,at_,v,e,is,small⟩⟩
  · exact ⟨x,run,.inr no⟩

/-- A part that a flag asks for. -/
def asked {α : Type} (yes : Bool) (g : Get α) : Get (Option α) := if yes then do return some (← g) else Pure.pure none

/-- Limits in one line. -/
def flat : Get WasmLink.Limits := do
  let c ← flags16
  let min ← WasmLink.Parse.address (c &&& 4 != 0)
  let max ← asked (c &&& 1 != 0) (WasmLink.Parse.address (c &&& 4 != 0))
  let page ← asked (c &&& 8 != 0) Codec.u32.get
  return ⟨min,max,c &&& 2 != 0,c &&& 4 != 0,page⟩

theorem optional_get {α : Type} [DecidableEq α] {yes : Bool} {c : Codec α} {b : ByteArray} {p q : Nat} {v : Option α}
    (h : (Codec.optional yes c).get b p = .ok (v,q)) : asked yes c.get b p = .ok (v,q) := by
  cases yes <;> exact h

theorem limits_flat {b : ByteArray} {p q : Nat} {l : WasmLink.Limits} (h : WasmLink.Tables.limits.get b p = .ok (l,q)) : flat b p = .ok (l,q) := by
  obtain ⟨c,q0,first,h⟩ := WasmLink.Parse.get_bind.1 h
  beta_reduce at h
  by_cases small : c < 16
  · rw [ite_eq_left small] at h
    obtain ⟨⟨min,max,page⟩,_,k0,e0⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 e0
    obtain ⟨min',q1,h1,k1⟩ := WasmLink.Parse.get_bind.1 k0
    obtain ⟨⟨max',page'⟩,q2,k2,k3⟩ := WasmLink.Parse.get_bind.1 k1
    obtain ⟨e1,rfl⟩ := WasmLink.Parse.get_pure.1 k3
    cases e1
    obtain ⟨max',q3,h2,k4⟩ := WasmLink.Parse.get_bind.1 k2
    obtain ⟨page',q4,h3,k5⟩ := WasmLink.Parse.get_bind.1 k4
    obtain ⟨e2,rfl⟩ := WasmLink.Parse.get_pure.1 k5
    cases e2
    have width : WasmLink.Parse.address (c &&& 4 != 0) = (Codec.unsigned (if c &&& 4 = 0 then 32 else 64)).get := by
      unfold WasmLink.Parse.address
      by_cases z : c &&& 4 = 0 <;> simp [z]
    refine WasmLink.Parse.get_bind.2 ⟨c,q0,WasmLink.Parse.get_bind.2 ⟨c,q0,first,WasmLink.Parse.get_check.2 ⟨decide_eq_true (UInt8.lt_iff_toNat_lt.mp small),rfl⟩⟩,?_⟩
    rw [width]
    exact WasmLink.Parse.get_bind.2 ⟨_,_,h1,WasmLink.Parse.get_bind.2 ⟨_,_,optional_get h2,WasmLink.Parse.get_bind.2 ⟨_,_,optional_get h3,rfl⟩⟩⟩
  · rw [ite_eq_right small] at h
    exact absurd h (WasmLink.Parse.get_fail (b := b))

theorem flag_bits {v : Std.U32} {c : UInt8} (h : v.val = c.toNat) (small : c.toNat < 16) :
    (v &&& 1#u32 != 0#u32) = (c &&& 1 != 0) ∧ (v &&& 4#u32 != 0#u32) = (c &&& 4 != 0) ∧ (v &&& 8#u32 != 0#u32) = (c &&& 8 != 0) ∧
      (v &&& ~~~5#u32 = 0#u32 → (c &&& 8 != 0) = false) := by
  have e : v = ⟨BitVec.ofNat 32 c.toNat⟩ := (UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq (by
    change v.val = (BitVec.ofNat 32 c.toNat).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact h))
  have f : c = .ofNat c.toNat := by simp
  subst e
  generalize c.toNat = n at f small ⊢
  subst f
  interval_cases n <;> decide

theorem maximum_meets (r : Reader) {v : Std.U32} {yes : Bool} (is : (v &&& 1#u32 != 0#u32) = yes) (wide : Bool) :
    Meets r (asked yes (WasmLink.Parse.address wide)) (Gives fun m w => m.map (·.val) = w) Fails (bald_wasm_object_sections.maximum r v wide) := by
  unfold bald_wasm_object_sections.maximum asked
  refine Meets.as ?_ (Straight.pass rfl _)
  rw [is]
  cases yes with
  | false => exact Meets.pure ⟨_,rfl,rfl⟩
  | true =>
    simp only [ite_true]
    gets_last ((address_reads r wide).meets) with m r1 w same1 is1
    exact Meets.pure ⟨_,rfl,congrArg some is1⟩

theorem page_meets (r : Reader) {v : Std.U32} {yes : Bool} (is : (v &&& 8#u32 != 0#u32) = yes) :
    Meets r (asked yes Codec.u32.get) (Gives fun p _ => p.val < 32) Fails (bald_wasm_object_sections.page_bits r v) := by
  unfold bald_wasm_object_sections.page_bits asked
  refine Meets.as ?_ (Straight.pass rfl _)
  cases yes with
  | false =>
    refine Meets.as ?_ (ite_eq_left (by simpa using is))
    exact Meets.pure ⟨_,rfl,by decide⟩
  | true =>
    refine Meets.as ?_ (ite_eq_right (by simpa using is))
    simp only [ite_true]
    gets_last ((u32_reads r).meets) with m r1 w same1 is1
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    by_cases small : m.val < 32
    · refine Meets.as ?_ (ite_eq_right (by rw [show decide (m < 32#u32) = true from decide_eq_true small]; simp))
      exact Meets.pure ⟨_,rfl,small⟩
    · refine Meets.as ?_ (ite_eq_left (by rw [show decide (m < 32#u32) = false from decide_eq_false small]; rfl))
      exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,rfl⟩

def Returns {α : Type} (run : Result α) : Prop := ∃ x, run = ok x

theorem Returns.then {α β : Type} {run : Result α} {K : α → Result β} (h : Returns run) (k : ∀ x, Returns (K x)) : Returns (run >>= K) := by
  obtain ⟨x,run⟩ := h
  rw [run,Straight.pass rfl K]
  exact k x

theorem Returns.as {α : Type} {run run' : Result α} (h : Returns run) (e : run' = run) : Returns run' := e ▸ h

theorem Returns.ok {α : Type} (x : α) : Returns (ok x) := ⟨x,rfl⟩

/-- The check of a memory's size returns. What it refuses is of no matter here. -/
theorem pages_total (lo : Std.U64) (hi : Option Std.U64) (bits page : Std.U32) (b : bits.val = 32 ∨ bits.val = 64) (p : page.val < 32) :
    Returns (bald_wasm_object_sections.check_pages lo hi bits page) := by
  have maybe {F : Type} (f : core.ops.function.FnOnce F Std.U64 Bool) (total : ∀ c x, Returns (f.call_once c x)) (c : F) :
      Returns (core.option.Option.is_none_or f hi c) := by
    cases hi with
    | none => exact .ok _
    | some x => exact total c x
  have refused {e : Result anyhow.Error} (h : Returns e) : Returns (do let error ← e; Result.ok (core.result.Result.Err error) : Result (Answer Unit)) :=
    h.then fun _ => .ok _
  unfold bald_wasm_object_sections.check_pages
  refine Returns.then (maybe _ (fun c x => .ok _) _) fun b1 => ?_
  refine Returns.then ⟨_,not_ok _⟩ fun b2 => ?_
  split
  · exact Returns.then (.ok _) fun _ => Returns.then (.ok _) fun _ => .ok _
  · obtain ⟨i,sub,wsub,iv⟩ := Straight.minus32 bits page (by omega)
    have few : i.val < 128 := by omega
    first
      | refine Returns.as ?_ (Straight.pass sub _)
      | refine Returns.as ?_ (Straight.pass (congrArg Result.ok wsub) _)
    refine Returns.then (by first | exact ⟨_,Straight.shlBy _ i few⟩ | exact .ok _) fun j => ?_
    refine Returns.then (.ok _) fun k => ?_
    refine Returns.then ?_ fun b3 => Returns.then ⟨_,not_ok _⟩ fun b4 => ?_
    · split
      · exact maybe _ (fun c x => Returns.then (.ok _) fun _ => .ok _) _
      · exact .ok _
    · split
      · exact Returns.then (.ok _) fun _ => Returns.then (.ok _) fun _ => .ok _
      · exact .ok _

theorem memory_meets (r : Reader) (what : Str) : Meets r WasmLink.Tables.limits.get (Gives fun v w => v = w.wide) Fails (bald_wasm_object_sections.memory_limits r what) := by
  refine Meets.weaken (g := flat) (good := Gives fun v w => v = w.wide) ?_ (fun w q h => ⟨w,limits_flat h,fun _ _ h => h⟩)
  unfold bald_wasm_object_sections.memory_limits flat
  gets_last (flags_meets r) with v r1 c same1 is1
  obtain ⟨m1,m4,m8,-⟩ := flag_bits is1.1 is1.2
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  split
  · exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),_,_,rfl⟩
  refine Meets.as ?_ (Straight.pass rfl _)
  rw [m4]
  gets_last ((address_reads r1 (c &&& 4 != 0)).meets) with lo r2 w2 same2 is2
  gets_last (maximum_meets r2 m1 (c &&& 4 != 0)) with hi r3 w3 same3 is3
  gets_last (page_meets r3 m8) with page r4 w4 same4 is4
  obtain ⟨bits,run,b⟩ : ∃ bits : Std.U32, (if (c &&& 4 != 0) = true then ok 64#u32 else ok 32#u32 : Result Std.U32) = ok bits ∧ (bits.val = 32 ∨ bits.val = 64) := by
    split
    · exact ⟨_,rfl,.inr rfl⟩
    · exact ⟨_,rfl,.inl rfl⟩
  refine Meets.as ?_ (Straight.pass run _)
  obtain ⟨x,run⟩ := pages_total lo hi bits page b is4
  refine Meets.as ?_ (Straight.pass run _)
  cases x with
  | Ok _ => exact (Meets.pure ⟨_,rfl,rfl⟩).as (Straight.pass rfl _)
  | Err e => exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩

/-- What Bald keeps of a table's type. -/
def TableHeld (t : bald_wasm_types.table_type.TableType) (w : WasmLink.TableType) : Prop :=
  value t.element = w.element ∧ Packed0 t.element ∧ t.wide = w.limits.wide ∧ t.minimum.val = w.limits.min ∧ t.maximum.map (·.val) = w.limits.max

theorem scalar_not {v : Std.U32} {t : WasmLink.ValType} (h : value v = t ∧ Packed0 v) (ref : WasmLink.Tables.ValType.isRef t = true) : ¬ (123 ≤ v.val ∧ v.val ≤ 127) := by
  rintro ⟨lo,hi⟩
  rw [← h.1] at ref
  unfold value at ref
  rw [Nat.mod_eq_of_lt (by omega)] at ref
  generalize v.val = n at lo hi ref
  interval_cases n <;> cases ref

theorem table_meets (r : Reader) : Meets r WasmLink.Tables.tableType.get (Gives TableHeld) Fails (bald_wasm_types.table_type.TableType.read r) := by
  refine Meets.weaken (g := do
    let t ← valType.get
    Get.check (WasmLink.Tables.ValType.isRef t) ""
    let l ← flat
    return (⟨t,l⟩ : WasmLink.TableType)) (good := Gives TableHeld) ?_ (fun w q h => ⟨w,?_,fun _ _ h => h⟩)
  · unfold bald_wasm_types.table_type.TableType.read
    gets_last (value_meets r) with v r1 t same1 is1
    refine Meets.check fun ref => ?_
    have no := scalar_not is1 ref
    have scalar : (if 123#u32 ≤ v then (do
        let b1 : Bool ← if v ≤ 127#u32 then ok true else ok false
        ok (r1,b1)) else ok (r1,false) : Result (Reader × Bool)) = ok (r1,false) := by
      by_cases lo : 123 ≤ v.val
      · refine (ite_eq_left (show 123#u32 ≤ v from lo)).trans ?_
        exact (Straight.pass (ite_eq_right (show ¬ v ≤ 127#u32 from fun hi => no ⟨lo,hi⟩)) _).trans rfl
      · exact ite_eq_right (show ¬ 123#u32 ≤ v from lo)
    refine Meets.as ?_ (Straight.pass scalar _)
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    refine Meets.as ?_ (ite_eq_right (by simp))
    unfold flat
    simp only [get_assoc,get_pure_bind]
    gets_last (flags_meets r1) with f r2 c same2 is2
    obtain ⟨m1,m4,-,m8⟩ := flag_bits is2.1 is2.2
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    by_cases known : f &&& ~~~5#u32 = 0#u32
    case neg =>
      refine Meets.as ?_ (ite_eq_left (by rw [decide_eq_false known]; rfl))
      exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,rfl⟩
    refine Meets.as ?_ (ite_eq_right (by rw [decide_eq_true known]; simp))
    refine Meets.as ?_ (Straight.pass rfl _)
    rw [m4,m8 known]
    gets_last ((address_reads r2 (c &&& 4 != 0)).meets) with lo r3 w3 same3 is3
    refine Meets.as ?_ (Straight.pass rfl _)
    rw [m1]
    unfold asked
    simp only [Bool.false_eq_true,ite_false,get_pure_bind]
    by_cases more : (c &&& 1 != 0) = true
    · simp only [more,ite_true,get_assoc,get_pure_bind]
      gets_last ((address_reads r3 (c &&& 4 != 0)).meets) with hi r4 w4 same4 is4
      refine Meets.as ?_ (Straight.pass rfl _)
      refine Meets.as ?_ (Straight.pass (not_ok _) _)
      split
      · exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,rfl⟩
      · exact Meets.pure ⟨_,rfl,is1.1,is1.2,rfl,is3,congrArg some is4⟩
    · simp only [more,Bool.false_eq_true,ite_false,get_pure_bind]
      refine Meets.as ?_ (Straight.pass rfl _)
      refine Meets.as ?_ (Straight.pass (not_ok _) _)
      refine Meets.as ?_ (ite_eq_right (by simp))
      exact Meets.pure ⟨_,rfl,is1.1,is1.2,rfl,is3,rfl⟩
  · obtain ⟨⟨t,l⟩,_,h1,e0⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 e0
    obtain ⟨t',_,ht,h1⟩ := WasmLink.Parse.get_bind.1 h1
    obtain ⟨l',_,hl,h2⟩ := WasmLink.Parse.get_bind.1 h1
    obtain ⟨e1,rfl⟩ := WasmLink.Parse.get_pure.1 h2
    cases e1
    obtain ⟨t'',_,hv,h3⟩ := WasmLink.Parse.get_bind.1 ht
    obtain ⟨ref,h4⟩ := WasmLink.Parse.get_check.1 h3
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h4
    exact WasmLink.Parse.get_bind.2 ⟨_,_,hv,WasmLink.Parse.get_check.2 ⟨ref,WasmLink.Parse.get_bind.2 ⟨_,_,limits_flat hl,rfl⟩⟩⟩

#print axioms memory_meets
#print axioms table_meets
end WasmParse

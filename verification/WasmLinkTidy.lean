import WasmLinkEntries
import WasmLinkValidCodes
import WasmLinkConstants

/-! The typing rules for constant expressions and element segments that a linker makes itself (`Tidy`). -/
namespace WasmLink.Meaning
open CoreLink Tables

variable {C : Context} {m : Module}

/-- An expression of one instruction. -/
theorem one_decodes {e : Expr} {s : Bytes} {x : WasmLink.Op} (bytes : e.toList = s ++ [0x0b]) (reads : Takes readToken s (.op x)) :
    decodeExpr e = .ok (.op x .nil) := by
  have start : left e 0 = s ++ [0x0b] := by
    rw [toList_data] at bytes
    exact bytes
  have tok := reads e 0 _ (Nat.zero_le _) start
  have final := read_nops (n := 0) (now := [.op x]) (left_step (Nat.zero_le _) start) (left_append start)
  have first := code_step (s := ⟨[], []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, final⟩⟩
  have full := code_fuel (s := ⟨[], []⟩) (Nat.zero_le _) first (e.size+1-0) (by omega)
  simp only [decodeExpr, bind_ok, Prod.exists]
  exact ⟨_, _, full, (), by simp [require], rfl⟩

theorem one_constant {e : Expr} {s : Bytes} {x : WasmLink.Op} {t u : ValType} {globals : Nat} (bytes : e.toList = s ++ [0x0b])
    (reads : Takes readToken s (.op x)) (plain : x.constant C globals = true) (gives : signature C [] x = some ([], [t])) (fits : t.fits C u = true) :
    ConstExpr C globals e u :=
  ⟨_, one_decodes bytes reads, by simp [Code.constant, plain], .op (ins := []) (below := []) (.fixed gives rfl) (.nil (by simp [stack, allFit, Ty.fits, fits]))⟩

private theorem list_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_data]

private theorem list_single (x : UInt8) : (single x).toList = [x] := by
  rw [toList_data]; rfl

/-- The instruction of a fixed address. -/
def addressed (wide : Bool) (n : Nat) : Tables.Constant :=
  if wide then .i64 (BitVec.ofNat 64 n).toInt else .i32 (BitVec.ofNat 32 n).toInt

theorem addressed_constant {globals n : Nat} {wide : Bool} (small : n < 2^(if wide then 64 else 32)) :
    ConstExpr C globals (expression [addressed wide n]) (word wide) := by
  refine one_constant (s := (Op.const wide n).code) ?_ (plain_reads (o := .const wide n) rfl small) rfl rfl (by cases wide <;> rfl)
  have signed : ∀ (wide : Bool), n < 2^(if wide then 64 else 32) →
      signedOf wide n = if wide then (BitVec.ofNat 64 n).toInt else (BitVec.ofNat 32 n).toInt := by
    intro wide small
    cases wide <;> simp only [signedOf, Bool.false_eq_true, ite_true, ite_false, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at small ⊢ <;>
      rw [Nat.mod_eq_of_lt small] <;> split <;> split <;> omega
  have is := signed wide small
  have put : expression [addressed wide n] = single (if wide then 0x42 else 0x41) ++ putSigned (signedOf wide n) ++ single 0x0b := by
    rw [is]
    cases wide <;> simp [expression, constants, addressed] <;> rfl
  rw [put, list_append, list_append, list_single, list_single, toList_data]
  cases wide <;> rfl

theorem global_constant {globals n : Nat} {g : GlobalType} (small : n < 2^32) (before : n < globals) (at_ : C.globals[n]? = some g)
    (still : g.mutable = false) (same : g.type.fits C g.type = true) : ConstExpr C globals (expression [.global n]) g.type := by
  refine one_constant (s := (Op.globalGet n).code) ?_ (plain_reads (o := .globalGet n) rfl small) (by simp [WasmLink.Op.constant, before, at_, still])
    (by simp [signature, at_]) same
  have : expression [.global n] = single 0x23 ++ putUnsigned n ++ single 0x0b := by
    simp [expression, constants]; rfl
  rw [this, list_append, list_append, list_single, list_single, toList_data]
  simp [Op.code, numberBytes]

theorem function_bytes (n : Nat) : (functionRef n).toList = (0xd2 :: numberBytes n) ++ [0x0b] := by
  have : functionRef n = single 0xd2 ++ putUnsigned n ++ single 0x0b := by
    simp [functionRef, expression, constants]; rfl
  rw [this, list_append, list_append, list_single, list_single, toList_data]
  simp [numberBytes]

theorem function_reads {n : Nat} (small : n < 2^32) : Takes readToken (0xd2 :: numberBytes n) (.op (.refFunc n)) := by
  refine (Takes.nat 0xd2).bind ?_
  have : Takes (readOp 0xd2) (numberBytes n) (.refFunc n) := (number_takes small).bind_pure rfl
  exact this.bind_pure rfl

theorem function_names {n : Nat} (small : n < 2^32) : Expr.funcs (functionRef n) = [n] := by
  simp [Expr.funcs, one_decodes (function_bytes n) (function_reads small), Code.funcs]

/-- A function that a segment lists may be named there. -/
theorem function_constant {counted : Bool} {globals n : Nat} (small : n < 2^32) (there : n < (m.context counted).funcs.size) (named : n ∈ m.declares) :
    ConstExpr (m.context counted) globals (functionRef n) functionType := by
  refine one_constant (function_bytes n) (function_reads small) rfl (t := .ref false (m.context counted).funcs[n]) ?_ ?_
  · simp [signature, declared_mem named there, when, there]
  · simp only [functionType, ValType.fits, heapFits]
    simp

theorem listed_declares {e : Element} (mem : e ∈ m.elements) {fs : List Nat} (items : e.items = (fs.map functionRef).toArray) {n : Nat} (at_ : n ∈ fs)
    (small : n < 2^32) : n ∈ m.declares := by
  simp only [Module.declares, List.mem_append, List.mem_flatMap]
  exact .inr ⟨e, by simpa using mem, functionRef n, by rw [items]; simpa using ⟨n, at_, rfl⟩, by simp [function_names small]⟩

/-- **A segment that lists functions of the module is well typed**, if its place is. -/
theorem listed_valid {counted : Bool} {p : Placement} {fs : List Nat} (mem : ⟨p, functionType, (fs.map functionRef).toArray⟩ ∈ m.elements)
    (inside : ∀ n ∈ fs, n < (m.context counted).funcs.size ∧ n < 2^32) (place : ∀ t o, p = .active t o →
      ∃ T, (m.context counted).tables[t]? = some T ∧ T.element = nullableFunctionType ∧
        ConstExpr (m.context counted) (m.context counted).globals.size o T.limits.address) :
    Element.Valid (m.context counted) ⟨p, functionType, (fs.map functionRef).toArray⟩ := by
  refine ⟨rfl, by simp [functionType, ValType.within]; omega, fun item hi => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ : ∃ n ∈ fs, functionRef n = item := by simpa using hi
    exact function_constant (inside n hn).2 (inside n hn).1 (listed_declares mem rfl hn (inside n hn).2)
  · cases p with
    | active t o =>
      obtain ⟨T, at_, type, offset⟩ := place t o rfl
      exact ⟨T, at_, by rw [type]; rfl, offset⟩
    | _ => trivial

#print axioms addressed_constant
#print axioms global_constant
#print axioms listed_valid
end WasmLink.Meaning

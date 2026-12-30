import RunForward
import RoomReserve
import WasmLinkWhole

/-! A module with a function, a memory and a byte of data, to which Bald adds room. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_room RunForward
namespace WasmRoomExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def image : Slice Std.U8 := slice [0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8, 1#u8,4#u8,1#u8,96#u8,0#u8,0#u8, 3#u8,2#u8,1#u8,0#u8,
  5#u8,3#u8,1#u8,0#u8,1#u8, 10#u8,4#u8,1#u8,2#u8,0#u8,11#u8, 11#u8,7#u8,1#u8,0#u8,65#u8,0#u8,11#u8,1#u8,42#u8]

theorem up {a : Nat} {i : Std.I32} {h} (shift : 0 ≤ i.val ∧ i.val < 32) (small : a*2^i.val.toNat ≤ 4294967295) : (num .Usize a h <<< i : Result Std.Usize) =
    ok (num .Usize (a*2^i.val.toNat) (below_two small)) := by
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftLeft_IScalar_spec (num .Usize a h) i _ shift.1 (by
    have := System.Platform.numBits_eq
    show i.val < System.Platform.numBits
    omega) rfl)
  rw [run]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,Nat.shiftLeft_eq]
  have lt := below_two small
  refine Nat.mod_eq_of_lt ?_
  simp only [UScalar.size]
  exact lt

theorem quotient {a b : Nat} {ha hb} (h : b ≠ 0) : (num .Usize a ha / num .Usize b hb : Result Std.Usize) = ok (num .Usize (a/b) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m,run,is⟩ := UScalar.div_spec (num .Usize a ha) (y := num .Usize b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq]))

theorem product {a b : Nat} {ha hb} (h : a*b ≤ 4294967295) : (num .Usize a ha * num .Usize b hb : Result Std.Usize) = ok (num .Usize (a*b) (below_two h)) := by
  obtain ⟨m,run,is⟩ := Straight.result (UScalar.mul_spec (x := num .Usize a ha) (y := num .Usize b hb) (by
    rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq]; rw [UScalar.max_USize_eq]; exact fits h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq]))

/-- Without overflow checks. -/
theorem up_wraps {a k : Nat} {h hk} (shift : k < 32) (small : a*2^k ≤ 4294967295) : Std.Usize.wrapping_shl (num .Usize a h) (num .U32 k hk) = num .Usize (a*2^k) (below_two small) := by
  have bits := System.Platform.numBits_eq
  have lt := below_two small
  refine UScalar.eq_of_val_eq ?_
  show ((num .Usize a h).bv.shiftLeft ((num .U32 k hk).val % UScalarTy.Usize.numBits)).toNat = _
  have size : k % UScalarTy.Usize.numBits = k := Nat.mod_eq_of_lt (by show k < System.Platform.numBits; omega)
  have value : (num .Usize a h).bv.toNat = a := UScalar.ofNatCore_val_eq _
  rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,size,BitVec.shiftLeft_eq,BitVec.toNat_shiftLeft,value,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt lt

theorem product_wraps {a b : Nat} {ha hb} (h : a*b ≤ 4294967295) : Std.Usize.wrapping_mul (num .Usize a ha) (num .Usize b hb) = num .Usize (a*b) (below_two h) :=
  (OverflowMode.mulSize (product h)).2

theorem most : UScalar.cast .Usize core.num.U32.MAX = num .Usize 4294967295 (below_two (Nat.le_refl _)) := UScalar.eq_of_val_eq (by
  rw [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (below_two (Nat.le_refl _)))

/-- A size with five bytes. -/
theorem spelled {n : Nat} {h} : padded (num .U32 n h) = ok (.from [num .U8 (n%128+128) (by show _ < 2^8; omega),num .U8 (n/128%128+128) (by show _ < 2^8; omega),
    num .U8 (n/128/128%128+128) (by show _ < 2^8; omega),num .U8 (n/128/128/128%128+128) (by show _ < 2^8; omega),
    num .U8 (n/128/128/128/128) (by have : n < 2^32 := h; show _ < 2^8; omega)] rfl) := by
  obtain ⟨r,run,is⟩ := WasmRoomSize.padded_ok (num .U32 n h)
  rw [run]
  refine congrArg ok ((Array.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun a b e => ?_) (is.trans ?_)))
  · exact UScalar.eq_equiv_bv_eq _ _ |>.mpr (congrArg UInt8.toBitVec e)
  · rw [Array.from_val,UScalar.ofNatCore_val_eq]
    simp only [CoreLink.padded,List.map_cons,List.map_nil]
    rw [LinkBytes.raw_ofNat _ _ (UScalar.ofNatCore_val_eq _),LinkBytes.raw_ofNat _ _ (UScalar.ofNatCore_val_eq _),LinkBytes.raw_ofNat _ _ (UScalar.ofNatCore_val_eq _),
      LinkBytes.raw_ofNat _ _ (UScalar.ofNatCore_val_eq _),LinkBytes.raw_ofNat _ _ (UScalar.ofNatCore_val_eq _)]

/-- The span of a small section takes a power of two. -/
theorem power {h} : core.num.Usize.checked_next_power_of_two (num .Usize 65548 h) = some (num .Usize 131072 (below_two (by decide))) := by
  unfold core.num.Usize.checked_next_power_of_two UScalar.checked_next_power_of_two
  rw [UScalar.ofNatCore_val_eq,show UScalar.ceilPow2 65548 = 131072 by decide +kernel]
  have fits_ : UScalar.check_bounds .Usize 131072 := (UScalar.check_bounds_eq_inBounds .Usize _).mpr (below_two (by decide))
  unfold UScalar.tryMkOpt
  rw [dite_eq_left fits_]

theorem name_ : NAME.val = [98#u8,97#u8,108#u8,100#u8,46#u8,114#u8,111#u8,111#u8,109#u8] := by unfold NAME; decide +kernel

theorem grown : ∃ w, reserve image = ok (some w) := by
  apply Exists.intro
  set_option maxRecDepth 100000 in
  forward [power,spelled,name_,up,up_wraps,quotient,product,product_wraps,most,core.cmp.impls.OrdUsize.min,core.cmp.impls.OrdUsize.max,image,slice]
  rfl

def program : WasmLink.Module where
  types := #[⟨[],[]⟩]
  functions := #[⟨0,⟨#[0,11]⟩⟩]
  memories := #[⟨1,none,false,false,none⟩]
  data := #[⟨.active 0 ⟨#[65,0,11]⟩,⟨#[42]⟩⟩]

open WasmLink.Tables (Laid Frame Fits)
def code : ByteArray := ⟨#[1,2,0,11]⟩
def data : ByteArray := ⟨#[1,0,65,0,11,1,42]⟩

theorem whole : Fits program none (some code) (some data) := by
  constructor
  all_goals first | decide +kernel | with_unfolding_all rfl

/-- No file has debug information to join. -/
def nothing : WasmLink.Meaning.Link := {options := {}, files := #[], listed := [], direct := [], groups := {}, chosen := {}}
theorem no_joins {strip} : nothing.joins strip = #[] := by simp [WasmLink.Meaning.Link.joins,WasmLink.Meaning.Link.contributions,nothing]

/-- The image decodes to the program, and the function's body is behind the number of functions. -/
theorem read : WasmLink.Meaning.Encoded {} nothing program ⟨0,#[2],{}⟩ (LinkBytes.bytes image.val) := by
  refine WasmLink.Tables.encoded_whole (first := []) (last := []) (count := none) (code := some code) (data := some data) whole rfl ?_ rfl (by rw [no_joins]; rfl) ?_
  · refine ⟨[.plain 1 ⟨#[1,96,0,0]⟩,.plain 3 ⟨#[1,0]⟩,.plain 5 ⟨#[1,0,1]⟩,.plain 10 code,.plain 11 data],?_,?_,?_⟩
    · intro f mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact Frame.plain_good (by decide +kernel)
    · rw [show image.val = _ from Slice.from_val _ _]; decide +kernel
    · with_unfolding_all rfl
  · refine .inr ⟨_,rfl,rfl,?_⟩
    intro y mem
    rw [show (#[2] : Array Nat).toList.zip (program.functions.map (·.body)).toList = [(2,⟨#[0,11]⟩)] by with_unfolding_all rfl] at mem
    cases List.mem_singleton.mp mem
    unfold WasmLink.Stands
    decide +kernel

/-- **The bigger file holds the same module**, but for sections of zeros, and the function's body is where it was in its section. -/
theorem same_module : ∃ w more, reserve image = ok (some w) ∧ WasmLink.Tables.decode (LinkBytes.bytes w.val) = .ok {program with customs := more.toArray} ∧
    WasmLink.Tables.Roomier [] more ∧ WasmLink.Meaning.Located (LinkBytes.bytes w.val) {program with customs := more.toArray} #[] ⟨0,#[2],{}⟩ := by
  obtain ⟨w,run⟩ := grown
  obtain ⟨more,same_,roomier,places⟩ := RoomReserve.reserve_exact read.1 run
  exact ⟨w,more,run,same_,roomier,places _ _ (by have := read.2; rwa [no_joins] at this)⟩

#print axioms same_module
end WasmRoomExample

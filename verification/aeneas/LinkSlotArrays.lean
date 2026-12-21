import LinkSlotContext
import LinkSlotWrites

/-! Track the initialized local prefix during the serial walk.
The remaining addresses start at zero and the flags are uninitialized. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types
open LinkReference.Batch LinkObjects Relr.Elf.Objects
namespace LinkReference.Slots
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Shape (s : Symbols) : Prop where
  boundary : s.firstGlobal.val ≤ s.rows.length
  count : s.rows.length ≤ 2^32

theorem shape {select j l g idx b} {f : FileInfo} (partition : Partitioned f)
    (bound : f.symbols.size ≤ 2^32) : Shape (collect select j l g idx b f) := by
  have small : (collect select j l g idx b f).firstGlobal.val ≤ firstNonlocal f :=
    (BitVec.toNat_ofNat ..).le.trans (Nat.mod_le _ _)
  constructor
  · simp only [collect,List.length_map,List.length_range,count]
    refine Nat.le_min.mpr ⟨?_,?_⟩
    · scalar_tac
    · exact small.trans (partition.bound.trans (Nat.le_max_right ..))
  · simp only [collect,List.length_map,List.length_range,count]
    omega

def staged {α : Type} (s : Symbols) (n : Nat) (localValue : Nat → α) (empty : α) : Slice α :=
  .from ((List.range s.rows.length).map fun i => if i < n then localValue i else empty)
    (by simpa using s.fits)

def valuesAt (s : Symbols) (n : Nat) := staged s n (fun i => (targetAt s i).address) 0#u64

def addresses (s : Symbols) := valuesAt s s.firstGlobal.val

/-- Ordinary locals, including symbol zero, have no import bits. -/
def flagsAt (wide : Bool) (s : Symbols) (n : Nat) :=
  staged s n (fun i => some (wideFlag wide (targetAt s i).address 0#u8)) none

def flags (wide : Bool) (s : Symbols) := flagsAt wide s s.firstGlobal.val

theorem fresh (wide : Bool) (s : Symbols) {i : Nat} (inside : i < s.rows.length) :
    (valuesAt s 0).val[i]? = some 0#u64 ∧ (flagsAt wide s 0).val[i]? = some none := by
  simp [valuesAt,flagsAt,staged,inside]

@[simp] theorem address_length (s : Symbols) : (addresses s).val.length = s.rows.length := by
  simp [addresses,valuesAt,staged]

@[simp] theorem flag_length (wide : Bool) (s : Symbols) : (flags wide s).val.length = s.rows.length := by
  simp [flags,flagsAt,staged]

theorem uninitialized (wide : Bool) (s : Symbols) (i : Nat) (gl : s.firstGlobal.val ≤ i) (inside : i < s.rows.length) :
    (addresses s).val[i]? = some 0#u64 ∧ (flags wide s).val[i]? = some none := by
  simp [addresses,flags,valuesAt,flagsAt,staged,inside,Nat.not_lt_of_ge gl]

/-- All flags are initialized before exposing the slice. The prefix
contains the supplied local results and the suffix comes from Rust. -/
theorem initialized {wide : Bool} {s : Symbols} {vs : Slice SymbolValue} {fs : Slice (Option Std.U8)}
    (values : Written (addresses s) vs s.firstGlobal.val (fun i => (expected wide s i).1))
    (bytes : Written (flags wide s) fs s.firstGlobal.val (fun i => some (expected wide s i).2)) :
    vs.val.length = s.rows.length ∧ fs.val.length = s.rows.length ∧
    ∀ i, i < s.rows.length →
      vs.val[i]? = some (expected wide s i).1 ∧ fs.val[i]? = some (some (expected wide s i).2) := by
  refine ⟨values.length.trans (address_length _),bytes.length.trans (flag_length _ _),?_⟩
  intro i inside
  by_cases lt : i < s.firstGlobal.val
  · rw [values.kept i lt,bytes.kept i lt]
    simp [addresses,flags,valuesAt,flagsAt,staged,inside,lt,expected]
  · have le := Nat.le_of_not_lt lt
    exact ⟨values.set i le (by simpa using inside), bytes.set i le (by simpa using inside)⟩

end LinkReference.Slots

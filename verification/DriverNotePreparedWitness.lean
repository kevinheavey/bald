import DriverNotePrepared

/-! Check the directory premises on the stripped static ET_EXEC. The controls
change the input to preparation, before any payload copy. -/
namespace DriverNotePrepared.Witness
open DriverFinish LinkFinish LinkEdit

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- ELF64 ET_EXEC, one RX LOAD, entry 0x40008c. The section table at
184 lists the null section, the allocated note and the name table. -/
private def own : ByteArray := ⟨List.toArray (
  [127,69,76,70,2,1,1] ++ zeros 9 ++
  [2,0,62,0,1,0,0,0,140,0,64] ++ zeros 5 ++ [64] ++ zeros 7 ++ [184] ++ zeros 11 ++
  [64,0,56,0,1,0,64,0,3,0,2,0] ++
  [1,0,0,0,5] ++ zeros 11 ++ [0,0,64] ++ zeros 5 ++ [0,0,64] ++ zeros 5 ++
  [149] ++ zeros 7 ++ [149] ++ zeros 7 ++ [0,16] ++ zeros 6 ++
  [4,0,0,0,4,0,0,0,3,0,0,0,71,78,85,0,1,2,3,4] ++
  [0xb8,60,0,0,0,0x31,0xff,0x0f,5] ++
  [0,46,110,111,116,101,46,103,110,117,46,98,117,105,108,100,45,105,100,0,
   46,115,104,115,116,114,116,97,98,0] ++ zeros (5+64) ++
  [1,0,0,0,7,0,0,0,2] ++ zeros 7 ++ [120,0,64] ++ zeros 5 ++ [120] ++ zeros 7 ++
  [20] ++ zeros 15 ++ [4] ++ zeros 15 ++
  [20,0,0,0,3] ++ zeros 19 ++ [149] ++ zeros 7 ++ [30] ++ zeros 15 ++ [1] ++ zeros 15)⟩

private def hex : Note := ⟨120,0,⟨#[0xde,0xad,0xbe,0xef]⟩⟩

private def lengths : Nat → Nat
  | 1 => 18
  | 2 => 9
  | _ => 0

theorem directory : Directory own lengths := by
  constructor <;> decide +kernel

theorem ready : Prepared own (some hex) := by
  exact fromNote (k := 1) directory (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hex.payload (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev candidate (b : ByteArray) (n : Note) (x : Image) (k : Fin x.rows.size) : Prop :=
  let r := x.rows[k.val]
  r.allocated = true ∧ r.name = ascii idName ∧ r.kind = 7 ∧ r.start = n.offset ∧
    r.size = 16 + n.payload.size ∧ (Relr.Elf.Format.of b).number b r.start 4 = 4 ∧
    (Relr.Elf.Format.of b).number b (r.start+4) 4 = n.payload.size ∧
    ∀ i : Fin x.rows.size, x.rows[i.val].allocated = true →
      x.rows[i.val].name = ascii idName → i.val = k.val

/-- Require a successful read so a broken ELF parser cannot pass a control. -/
private def excluded (b : ByteArray) (n : Note) : Bool :=
  match Image.read b with
  | .error _ => false
  | .ok x => decide (∀ k : Fin x.rows.size, ¬ candidate b n x k)

private theorem rejected {b n} (h : excluded b n = true) : ¬ Prepared b (some n) := by
  rintro ⟨x,k,r,d⟩
  unfold excluded at h
  rw [d.read] at h
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp d.row
  subst r
  have no := of_decide_eq_true h
  exact no ⟨k,lt⟩ ⟨d.allocated,d.named,d.kind,d.start,d.size,d.owner,d.width,d.unique⟩

-- Give the name table SHF_ALLOC and the same name as the note.
theorem duplicate : ¬ Prepared ((own.set! 312 1).set! 320 2) (some hex) := rejected (by decide +kernel)

theorem unallocated : ¬ Prepared (own.set! 256 0) (some hex) := rejected (by decide +kernel)

theorem wrongKind : ¬ Prepared (own.set! 252 1) (some hex) := rejected (by decide +kernel)

theorem wrongOwnerSize : ¬ Prepared (own.set! 120 3) (some hex) := rejected (by decide +kernel)

theorem wrongWidth : ¬ Prepared (own.set! 124 5) (some hex) := rejected (by decide +kernel)

#print axioms ready
#print axioms duplicate
#print axioms unallocated
#print axioms wrongKind
#print axioms wrongOwnerSize
#print axioms wrongWidth
end DriverNotePrepared.Witness

import MachoCutSplit
import MachoInputOthers
import MachoInputWitness
import Evaluate

/-! An object with two functions, of which the first calls the second. Bald and the Lean linker read it and cut it into pieces. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atoms.bald_macho_input MachoInputWitness
open LinkBytes (bytes)
namespace MachoObjectExample
set_option maxRecDepth 100000

def le (n v : Nat) : List Nat := (List.range n).map fun i => v/256^i%256
def word (v : Nat) : List Nat := le 4 v
def zeros (n : Nat) : List Nat := List.replicate n 0
def title (s : List Nat) : List Nat := s++zeros (16-s.length)
def text : List Nat := [95,95,84,69,88,84]
def commands : List Nat :=
  word 0x19++word 152++title []++le 8 0++le 8 16++le 8 208++le 8 16++word 7++word 7++word 1++word 0++
    title [95,95,116,101,120,116]++title text++le 8 0++le 8 16++word 208++word 2++word 224++word 1++word 0x80000400++zeros 12++
  word 2++word 24++word 232++word 2++word 264++word 8
/-- `_f` calls `_g`. -/
def file : List Nat := word 0xfeedfacf++word 0x0100000c++word 0++word 1++word 2++word 176++word 0x2000++word 0++commands++
  word 0x94000000++word 0xd65f03c0++word 0xd65f03c0++word 0xd503201f++word 0++word (1+2^24+2^26+2^27+2*2^28)++
  word 1++[0x0f,1,0,0]++le 8 0++word 4++[0x0f,1,0,0]++le 8 8++[0,95,102,0,95,103,0,0]
def octets : List Std.U8 := file.map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from octets (by rw [show octets.length = 272 by decide +kernel]; scalar_tac)
def name_ : Str := (Evaluate.text "a").deref

set_option maxHeartbeats 0 in
run_def object : parse_bytes_impl (σ := World) name_ data using reads_header, reads_command, reads_segment, reads_section, reads_symtab, reads_row, reads_reloc, reads_four,
  sizes_header, sizes_command, sizes_segment, sizes_section, sizes_symtab, sizes_row, sizes_reloc, sizes_four
set_option maxHeartbeats 0 in
run_def split : split_object (σ := World) false object none
end MachoObjectExample

import MachoDylibPaths
import MachoDylibWitness
import Evaluate

/-! A small dylib, as Bald and the Lean linker read it. It passes a library on, has a run path, and exports one function through its symbol table. -/
open Aeneas Aeneas.Std Result bald_macho_dylib MachoDylibWitness
open LinkBytes (bytes)
namespace MachoDylibFileExample
set_option maxRecDepth 100000

def word (n : Nat) : List Nat := [n%256,n/256%256,n/65536%256,n/16777216%256]
/-- A command with a name at `p`, after `more`. -/
def called (code p : Nat) (more : List Nat) (name_ : List Nat) : List Nat := word code++word (p+name_.length)++word p++more++name_
def commands : List Nat :=
  called 0xd 24 (word 2++word 0x20000++word 0x10000) [47,97,0,0,0,0,0,0]++called 0x8000001f 24 (word 2++word 0x10000++word 0x10000) [47,98,0,0,0,0,0,0]++
  called 0x8000001c 12 [] [47,114,0,0]++word 2++word 24++word 136++word 1++word 152++word 4
/-- `_a` is a weak definition. -/
def symbols : List Nat := word 1++[0x0f,1,0x80,0]++word 0x100++word 0++[0,95,97,0]
def file : List Nat := word 0xfeedfacf++word 0x0100000c++word 0++word 6++word 4++word 104++word 0++word 0++commands++symbols
def octets : List Std.U8 := file.map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from octets (by rw [show octets.length = 156 by decide +kernel]; scalar_tac)
def title : Str := (Evaluate.text "a").deref

set_option maxHeartbeats 0 in
run_def found : read_dylib (σ := World) title data 0x0100000c#i32 using reads_header, reads_command, reads_symtab, reads_row, reads_four, reads_id, sizes_id, sizes_header, sizes_command, sizes_four, sizes_row, sizes_symtab
set_option maxHeartbeats 0 in
run_def paths : run_paths (σ := World) data using reads_header, reads_command, reads_four, sizes_header, sizes_command, sizes_four

/-- **Both take the dylib, and say the same about it.** -/
theorem both : ∃ l, MachoLink.Library.readImage "a" (bytes data.val) = .ok l ∧ (MachoDylibRead.record found).Means l ∧ paths.val.map MachoDylibPaths.spelled = l.runpaths ∧
    paths.val.length = 1 ∧ found.reexported.val = ["/b"] ∧ found.weak_exports.val.length = 1 := by
  have some_ : (match MachoLink.Library.readImage "a" (bytes octets) with | .ok _ => true | .error _ => false) = true := by decide +kernel
  have data_ : data.val = octets := Slice.from_val _ _
  cases e : MachoLink.Library.readImage "a" (bytes octets) with
  | error => rw [e] at some_; cases some_
  | ok l =>
    rw [data_]
    exact ⟨l,e,MachoDylibRead.read_dylib_ok pods found_run (by rw [data_]; exact e),MachoDylibPaths.run_paths_ok pods paths_run (by rw [data_]; exact e),by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms both
end MachoDylibFileExample

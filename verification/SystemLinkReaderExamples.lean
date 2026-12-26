import SystemLinkInput

/-! The two ELF64 readers need not accept the same files. These are tests of the
readers, not evidence of a wrong link by Bald. -/
namespace ReaderExample
open Relr.Elf

/-- ELF64 x86-64 ET_REL with the null section, a one-byte section name table and no symbols. -/
def input (offset alignment : UInt8) : ByteArray :=
  ⟨(Array.range 193).map fun i => match i with
    | 0 => 127 | 1 => 69 | 2 => 76 | 3 => 70
    | 4 => 2 | 5 | 6 | 16 | 20 | 62 | 160 => 1
    | 18 => 62 | 40 | 52 | 58 => 64
    | 60 => 2 | 132 => 3 | 152 => 192
    | 88 => offset | 112 => alignment
    | _ => 0⟩

def systemReads (b : ByteArray) : Bool := (Format.readInfo {} 1 62 b).isOk
def olderReads (b : ByteArray) : Bool := (Objects.readInfoAs 8 1 b).isOk

theorem baseline : systemReads (input 0 0) = true ∧ olderReads (input 0 0) = true := by
  decide +kernel

theorem offset : systemReads (input 1 0) = true ∧ olderReads (input 1 0) = false := by
  decide +kernel

theorem alignment : systemReads (input 0 1) = false ∧ olderReads (input 0 1) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem decoded : (SystemLink.ObjectFile.decode (input 1 0)).isOk = true := by
  decide +kernel

/-- Five sections: null, strings, two symbols, their two extended index
words, and one byte of allocated PROGBITS. The second symbol names a
section directly. Its companion word must therefore be zero. -/
def withTable (target flags word : UInt8) : ByteArray :=
  -- Build the sparse rows in order so kernel reduction need not compare
  -- every byte offset with the positions of all the nonzero fields.
  let zeros := fun n => List.replicate n (0 : UInt8)
  ⟨Array.mk ([127,69,76,70,2,1,1] ++ zeros 9 ++ [1,0,62,0,1] ++ zeros 19 ++
    [64] ++ zeros 11 ++ [64] ++ zeros 5 ++ [64,0,5,0,1,0] ++
    zeros 64 ++
    (zeros 4 ++ [3] ++ zeros 19 ++ [192,1] ++ zeros 6 ++ [1] ++ zeros 31) ++
    (zeros 4 ++ [2] ++ zeros 19 ++ [200,1] ++ zeros 6 ++ [48] ++ zeros 7 ++
      [1,0,0,0,2,0,0,0,8] ++ zeros 7 ++ [24] ++ zeros 7) ++
    (zeros 4 ++ [18,0,0,0,flags] ++ zeros 15 ++ [248,1] ++ zeros 6 ++
      [8] ++ zeros 7 ++ [2] ++ zeros 7 ++ [4] ++ zeros 7 ++ [4] ++ zeros 7) ++
    (zeros 4 ++ [1,0,0,0,2] ++ zeros 16 ++ [2] ++ zeros 6 ++ [1] ++ zeros 15 ++ [1] ++ zeros 15) ++
    zeros 100 ++ [3,0,target] ++ zeros 21 ++ [word,0,0,0,42])⟩

/-- Check the actual symbol location as well as what the decoded section kept. -/
def observes (b : ByteArray) (target : Nat) (loaded : Bool) (data : List UInt8) : Bool :=
  match SystemLink.ObjectFile.decode b with
  | .error _ => false
  | .ok f => f.symbols[1]?.any (·.location == .inside target) &&
    f.sections[target]?.any (fun c => c.alloc == loaded && c.data.data.toList == data)

-- Kernel reduction cannot compute a hash bucket even for an empty map.
-- Simplify just that case by the library theorem, leaving other lookups alone.
private def lookup (m : Std.HashMap Nat (Array Objects.Section)) (i : Nat) :=
  if m.isEmpty then #[] else m.getD i #[]

private theorem lookup_eq (m : Std.HashMap Nat (Array Objects.Section)) (i : Nat) :
    m.getD i #[] = lookup m i := by
  unfold lookup
  split
  · exact Std.HashMap.getD_of_isEmpty (by assumption)
  · rfl

set_option maxHeartbeats 12000000

theorem companion : olderReads (withTable 3 0 0) = true ∧ observes (withTable 3 0 0) 3 false [] = true := by
  delta observes SystemLink.ObjectFile.decode SystemLink.readSection
  simp only [lookup_eq]
  decide +kernel

theorem ordinary : olderReads (withTable 4 0 0) = true ∧ observes (withTable 4 0 0) 4 true [42] = true := by
  delta observes SystemLink.ObjectFile.decode SystemLink.readSection
  simp only [lookup_eq]
  decide +kernel

theorem allocated : olderReads (withTable 3 2 0) = false ∧
    observes (withTable 3 2 0) 3 true (List.replicate 8 0) = true := by
  delta observes SystemLink.ObjectFile.decode SystemLink.readSection
  simp only [lookup_eq]
  decide +kernel

theorem strayWord : olderReads (withTable 4 0 1) = false ∧ systemReads (withTable 4 0 1) = false := by
  decide +kernel

#print axioms offset
#print axioms alignment
#print axioms decoded
#print axioms companion
#print axioms ordinary
#print axioms allocated
#print axioms strayWord
end ReaderExample

import DriverAppliedJobs

namespace DriverAppliedJobs.Examples
open LinkRoutes DriverJobJoin DriverFreshZeros

/- Two call rel32 instructions at offsets 0 and 12 targeting each other.
With addend -4, the fields hold 12 - 4 - 1 and 0 - 4 - 13 in little
endian. These are store lists, not a relocation evaluator or an ELF file. -/
private def forward : Stores := [(0,0xe8),(1,7),(2,0),(3,0),(4,0)]
private def backward : Stores := [(12,0xe8),(13,0xef),(14,0xff),(15,0xff),(16,0xff)]
private def family := [forward,[],backward]

private def ticks : List (Option Nat) :=
  [some 0,some 2,some 1,some 2,none,some 0,some 0,some 2,some 0,some 2,
   some 2,some 2,none,some 0,some 0]

private def log : List Event :=
  [(0,some (0,0xe8)),(2,some (12,0xe8)),(1,none),(2,some (13,0xef)),
   (0,some (1,7)),(0,some (2,0)),(2,some (14,0xff)),(0,some (3,0)),
   (2,some (15,0xff)),(2,some (16,0xff)),(2,none),(0,some (4,0)),(0,none)]

private def file := visible (zeros 17) log

private theorem ran : applyJobs family (zeros 17) ticks = some (log,file) := by rfl

theorem interleaved :
    Mixed family (stores log) ∧ Replay 17 family (zeros 17) file ∧
    file.data = #[0xe8,7,0,0,0,0,0,0,0,0,0,0,0xe8,0xef,0xff,0xff,0xff] := by
  refine ⟨(interleaving ran).1,fresh (mapped_eq (capacity := 20) (touches := [0,19])
    (by decide) (by simp)) ?_ ?_ ran,by decide⟩
  · simp [Bounded,family,forward,backward]
    grind
  · simp [Apart,family,forward,backward]
    grind

/-- Delete just the last zero store, retaining every return. The same
bytes are visible, but neither that log nor the shorter schedule works. -/
theorem omitted :
    visible (zeros 17) (log.eraseIdx 11) = file ∧
    (∀ ts out, applyJobs family (zeros 17) ts ≠ some (log.eraseIdx 11,out)) ∧
    (∀ initial, applyJobs family initial (ticks.eraseIdx 13) = none) := by
  refine ⟨?_,fun _ _ => missing (i := 0) (w := forward) rfl (by decide),
    fun _ => insufficient (i := 0) (w := forward) rfl (by decide)⟩
  apply ByteArray.ext
  decide

#print axioms interleaved
#print axioms omitted
end DriverAppliedJobs.Examples

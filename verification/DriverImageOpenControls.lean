import DriverImageOpen

/-! Controls over arbitrary writer buffers and placements. -/
namespace DriverImageOpen.Controls
open Relr.Elf LinkRoutes DriverWriters

variable {a : Placement} {h : Front} {n : Nat}

/-- Even an old ET_DYN is replaced by the last job. -/
theorem replace (sites : Sited a) (prod : Produced a h n) (old : ByteArray)
    (size : old.size = n) (stale : number old 16 2 = 3) :
    write old (emit 0 h.front) ≠ old := by
  intro eq
  have kind := (readback sites prod old size).kind
  rw [eq,stale] at kind
  contradiction

/-- Flipping just the native PIE flag changes the final e_type, even
when the buffer initially contained a valid static executable. -/
theorem pie (prod : Produced a h n) (old : ByteArray) (size : old.size = n) :
    number (write old (emit 0 {h with pie := true}.front)) 16 2 = 3 := by
  have := prod.reserved
  have := prod.split
  have := prod.directory
  let changed := {h with pie := true}
  obtain ⟨rest,eq⟩ := changed.installed old (by change 64 + 56*h.rows.length ≤ _; omega)
  let id := digits 7 0x00010102464c457f ++ [h.os,h.abi] ++ List.replicate 7 0
  refine DriverNoUnwindHeader.field id
    (digits 2 h.machine ++ digits 4 1 ++ digits 8 h.entry ++ digits 8 64 ++ h.middle ++
      digits 2 56 ++ digits 2 h.rows.length ++ h.last ++ h.rows.flatMap Front.row ++ rest)
    (by simp [id,digits_length]) ?_ (by decide)
  simpa only [changed,Front.front,Front.first,Front.middle,Front.last,id,ite_true,
    List.append_assoc] using eq

/-- A stale placement with a different ordered LOAD list cannot
describe the same returned bytes. -/
theorem wrongLoads {other : Placement} {b : ByteArray} (read : Readback a b)
    (different : other.loads ≠ a.loads) : ¬Readback other b :=
  fun bad => different (bad.loaded.symm.trans read.loaded)

theorem truncated (prod : Produced a h n) : ¬Produced a h (n-1) := by
  intro bad
  have := prod.directory
  have := bad.directory
  have := prod.ordinary.1
  omega

#print axioms replace
#print axioms pie
#print axioms wrongLoads
#print axioms truncated
end DriverImageOpen.Controls

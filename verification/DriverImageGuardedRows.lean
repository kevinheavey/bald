import DriverImageGuardedStores
import DriverOpenStatic

/-! Account for all rows, including non-LOADs. DriverProductionHeaders.Readback
gives the ordered LOAD projection. That projection alone would also admit
a spurious PT_GNU_RELRO after the stack. -/
namespace LinkReference.Equivalence.DriverImageGuarded
open LinkRoutes Relr.Elf

theorem onlyStack {rows native : List LinkReference.Program}
    (loaded : rows.filter (·.segment.kind == 1) = native)
    (count : rows.length = native.length + 1)
    {s : LinkReference.Program} (mem : s ∈ rows) (stack : s.segment.kind = 0x6474e551) :
    ∀ r ∈ rows, r.segment.kind = 1 ∨ r = s := by
  let other := fun r : LinkReference.Program => decide (¬ (r.segment.kind == 1) = true)
  have total := List.length_eq_countP_add_countP (l := rows) (·.segment.kind == 1)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,loaded,count] at total
  have len : (rows.filter other).length = 1 := Nat.add_left_cancel total.symm
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp len
  have unique (y) (m : y ∈ rows) (ne : y.segment.kind ≠ 1) : y = x := by
    have hit : y ∈ rows.filter other := List.mem_filter.mpr ⟨m,by simp [other,ne]⟩
    rwa [hx,List.mem_singleton] at hit
  intro r hr
  by_cases load : r.segment.kind = 1
  · exact .inl load
  · exact .inr ((unique r hr load).trans (unique s mem (by omega)).symm)

variable {ws : Stores} {old : ByteArray} {native : List LinkReference.Program}

theorem Front.kinds (front : Front ws native.length)
    (bounded : Stripped.bounded (write old ws) = true)
    (loaded : (loads (write old ws)).filter (·.segment.kind == 1) = native) :
    ∀ s ∈ segments (write old ws), s.kind = 1 ∨ s.kind = 0x6474e551 := by
  let b := write old ws
  have size : b.size = old.size := DriverOpenStatic.write_size old ws
  obtain ⟨room,stride,_,fits,_,limit⟩ := of_decide_eq_true bounded
  change 64 ≤ b.size at room
  rw [size] at room
  have start : number b 32 8 = 64 := front.start.read old (by omega) (by decide)
  have small : native.length + 1 < 65536 := by
    have le := List.length_filter_le (fun r : LinkReference.Program => r.segment.kind == 1)
      (loads (write old ws))
    rw [loaded,loads,List.length_map,List.length_range] at le
    omega
  have count : number b 56 2 = native.length + 1 := front.count.read old (by omega) small
  change number b 32 8 + 56 * number b 56 2 ≤ b.size at fits
  rw [start,count,size] at fits
  have stack : (readProgram b native.length).segment.kind = 0x6474e551 := by
    change number b (number b 32 8 + native.length * number b 54 2) 4 = _
    change number b 54 2 = 56 at stride
    rw [start,stride]
    exact front.stack.read old (by omega) (by decide)
  have mem : readProgram b native.length ∈ loads b :=
    List.mem_map_of_mem (List.mem_range.mpr (by rw [count]; omega))
  have len : (loads b).length = native.length + 1 := by simp [loads,count]
  intro s hs
  obtain ⟨r,hit,rfl⟩ := List.mem_map.mp hs
  rcases onlyStack loaded len mem stack r hit with h | h
  · exact .inl h
  · exact .inr (h ▸ stack)

#print axioms Front.kinds
end LinkReference.Equivalence.DriverImageGuarded

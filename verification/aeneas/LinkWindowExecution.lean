import LinkWindowAssembly
import LinkWindowSchedule

/-! An arbitrary sorted permutation, any worker count, and either
disposition. Returning false leaves the original buffer untouched. -/
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition

variable {ops cs : List Copy} {old out : ByteArray}

def attempt (here : Bool) (threads : Nat) (allWindows : Bool) (ops cs : List Copy)
    (b : Block) : Result (Bool × Block) := do
  if !pool here threads ops || !allWindows then ok (false,b)
  else
    let large ← enough ops
    if !large || !neighbors cs then ok (false,b)
    else
      let updated ← run cs 0 b
      ok (true,updated)

theorem separates {n} (safe : Parallel.prepare n ops) (ordered : Ordered cs ops) :
    neighbors cs :=
  (sorted ordered.1 ordered.2).mpr (Parallel.checked safe).2

private theorem effect (safe : Parallel.prepare old.size ops) (ordered : Ordered cs ops)
    (written : ByteStore.batch old (ops.flatMap Copy.writes) = some out) :
    Effect cs 0 old.size (bytes old) (bytes out) := by
  rw [(ByteStore.batchExact _ _ _ written).2]
  have all (x : Copy) (m : x ∈ cs) := (List.mem_filter.mp (ordered.1.mem_iff.mp m)).1
  refine ⟨adjacent.mp (separates safe ordered),?_,?_,?_⟩
  · intro x m
    obtain ⟨room,valid,_⟩ := (Parallel.checked safe).1 x (all x m)
    exact ⟨Nat.zero_le _,room,valid⟩
  · exact fun x m i h => Parallel.inside safe _ (all x m) i h
  · intro p _ _ free
    apply Parallel.untouched safe
    intro x m
    by_cases empty : x.input = []
    · rw [empty,List.length_nil]
      omega
    exact free x (ordered.1.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [empty]⟩))

theorem applied (host : old.size ≤ Std.Usize.max) (safe : Parallel.prepare old.size ops)
    (ordered : Ordered cs ops) (written : ByteStore.batch old (ops.flatMap Copy.writes) = some out) :
    ∃ fits, run cs 0 (Field.buffer old host) = ok (Field.buffer out fits) := by
  have len := (ByteStore.batchExact _ _ _ written).1
  obtain ⟨new,made,size,rep⟩ := assemble host (effect safe ordered written)
    (Field.buffer old host) (by rw [Field.buffer_size,zero_add]) block
  have fits : out.size ≤ Std.Usize.max := by omega
  refine ⟨fits,?_⟩
  have eq := Workers.exact rep (block (host := fits)) (by rw [size,Field.buffer_size,Field.buffer_size,len])
  rw [made,eq]

theorem dispatch (host : old.size ≤ Std.Usize.max) (bounded : ops.length ≤ Std.Usize.max)
    (safe : Parallel.prepare old.size ops) (ordered : Ordered cs ops)
    (written : ByteStore.batch old (ops.flatMap Copy.writes) = some out)
    (here : Bool) (threads : Nat) (allWindows : Bool) :
    ∃ fits, attempt here threads allWindows ops cs (Field.buffer old host) =
      ok (if eligible here threads allWindows ops then (true,Field.buffer out fits)
        else (false,Field.buffer old host)) := by
  obtain ⟨fits,ran⟩ := applied host safe ordered written
  refine ⟨fits,?_⟩
  have budget := counted safe host bounded
  rw [← workload safe] at budget
  simp only [attempt,budget,separates safe ordered,ran,eligible,bind_ok]
  by_cases h : pool here threads ops = true <;> cases allWindows <;> simp [h]
  split <;> split <;> first | rfl | omega

theorem complete (host : old.size ≤ Std.Usize.max) (bounded : ops.length ≤ Std.Usize.max)
    (safe : Parallel.prepare old.size ops) (here : Bool) (threads : Nat) (allWindows : Bool) :
    ∃ out fits, ByteStore.batch old (ops.flatMap Copy.writes) = some out ∧
      (∀ cs, Ordered cs ops → attempt here threads allWindows ops cs (Field.buffer old host) =
        ok (if eligible here threads allWindows ops then (true,Field.buffer out fits)
          else (false,Field.buffer old host))) ∧
      ∀ stride order, List.Perm order (splitAll stride (ops.flatMap Copy.writes)) →
        ByteStore.batch old order = some out := by
  obtain ⟨apart,room⟩ := Parallel.isolation safe
  obtain ⟨out,wrote⟩ := ByteStore.batchTotal old _ room
  have fits : out.size ≤ Std.Usize.max := (ByteStore.batchExact _ _ _ wrote).1.trans_le host
  refine ⟨out,fits,wrote,?_,?_⟩
  · intro cs ordered
    exact (dispatch host bounded safe ordered wrote here threads allWindows).choose_spec
  · intro stride order perm
    obtain ⟨_,serial,made,_⟩ := Parallel.complete old apart room perm
    exact made.trans (serial.symm.trans wrote)

end LinkPatch.Workers
#print axioms LinkPatch.Workers.applied
#print axioms LinkPatch.Workers.dispatch
#print axioms LinkPatch.Workers.complete

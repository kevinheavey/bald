import DriverPcDefaults
import DriverPcRelroControls

/-! Exercise the ordinary caller with the original RELRO-enabled site.
Give it a nonempty write vector to distinguish the returned script from
the default. Poison each live slot separately and both dead slots together. -/
open Aeneas Aeneas.Std Result
namespace DriverPcDefaults.Controls
open LoadStage DriverAddressPass.Route bald_layout_assign_addresses
open DriverPcRelro.Controls (site order)
open LayoutExample (text data value)

def writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit)) :=
  ⟨.from [⟨1#u32,3#u64,2#u64,nil⟩] (by scalar_tac)⟩

def observe (c : Calls Unit) : Option (List Nat) := do
  let xs : Slice Step.Section := .from [text,data] (by scalar_tac)
  let gs ← value (bald_layout_segments.default_segments (over grouped xs) order LayoutExample.grouping)
  let outs := over wrap (over DefaultCalls.given xs)
  let loads := DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)
  let (r,_,_,remaining) ← value (@ordinary.route Unit model c site false outs loads writes)
  let some (.Ok a) := r | none
  let [w] := a.script.script_writes.val | none
  return [a.segments.val.length,a.relro_size.val,a.block_bases.eh_frame.val,
    a.script_syms.entries.length,a.script_sym_sections.entries.length,
    w.out_sec.val,w.offset.val,w.len.val,remaining.val.length]

#guard observe (install calls) == some [3,0,0,0,0,1,3,2,0]
#guard observe (install {calls with function2 := (fun _ _ => fail .panic), function6 := (fun _ _ => fail .panic)}) ==
  some [3,0,0,0,0,1,3,2,0]
#guard (observe {install calls with function5 := fail .panic}).isNone
#guard (observe {install calls with function1 := fail .panic}).isNone
#guard (observe {install calls with function0 := fun _ _ _ _ => fail .panic}).isNone
#guard observe {install calls with function5 := ok ⟨none,nil,7#u64,nil⟩} == some [3,0,7,0,0,1,3,2,0]
#guard (value (decode Unit Unit 1)).isNone

theorem rejectEntry : ¬ ∃ m : Map Unit Unit, ((),()) ∈ m.entries ∧
    m.entries.length = Extracted.items := by
  rintro ⟨m,mem,h⟩
  rw [((map_exact Unit Unit).2 m).mp h] at mem
  cases mem

#print axioms rejectEntry
end DriverPcDefaults.Controls

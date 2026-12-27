import DriverProductionDuplicate
import SymbolStepCases

/-! Execute the translated shard with an observer satisfying the reporter
interface. These checks exercise the guard projection independently of
the missing concrete reporter. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
namespace LinkReference.Equivalence.DriverProductionDuplicate.Controls

open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

private def observer (input : Inputs (σ := Unit)) : Report (σ := Unit) (alloc.vec.Vec ResolveError) :=
  ⟨fun es g f j _ =>
    if suppressed input g.def f.val j.val then ok es
    else alloc.vec.Vec.push es ⟨"duplicate symbol",.Duplicate⟩⟩

theorem reports_exact (input : Inputs (σ := Unit)) : Clashes input (observer input) id := by
  intro _ es g f j c es' run
  simp only [observer] at run
  split at run
  · next h => simpa [h] using run.symm
  · next h =>
    rw [ite_eq_right h]
    exact ⟨_,rfl,run⟩

private def run (shndx : Std.U16) (info : Std.U8) (flags oldFlags : Std.U32)
    (many exclude : Bool) : Option (List Bool) := do
  let obj := fun binding bits =>
    { file 0#u32 { symbol binding with st_shndx := shndx } with
      gsym_meta := list [⟨1#u32,bits,0#u64,0#u64⟩] (by simp) }
  let input : Inputs (σ := Unit) :=
    ⟨list [obj 0x10#u8 oldFlags,obj info flags] (by simp),list [none,none],⟨false,many⟩⟩
  let t := { table with excludes := fun _ _ => ok exclude }
  let (_,_,_,es) ← got (walk_shard t (observer input) input none (list [])
    ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ (alloc.vec.Vec.new _))
  return es.val.map isDuplicate

-- Change only the policy, binding, section exclusion, absolute section,
-- or the JUST_SYMBOLS_SECTION bit on either occurrence.
#guard run 1#u16 0x10#u8 0#u32 0#u32 false false == some [true]
#guard run 1#u16 0x10#u8 0#u32 0#u32 true false == some []
#guard run 1#u16 0x20#u8 0#u32 0#u32 false false == some []
#guard run 1#u16 0x10#u8 0#u32 0#u32 false true == some []
#guard run 0xfff1#u16 0x10#u8 0#u32 0#u32 false false == some []
#guard run 1#u16 0x10#u8 32#u32 0#u32 false false == some []
#guard run 1#u16 0x10#u8 0#u32 32#u32 false false == some []

theorem policy :
    extend [] [[],publish false [true],[]] = [true] ∧
    extend [] [[],publish true [true],[]] = [] ∧
    checkErrors false [true] = none ∧ checkErrors true [true] = some () ∧
    checkErrors true [false,true] = none ∧ checkErrors false [] = some () := by decide

#print axioms reports_exact
#print axioms policy
end LinkReference.Equivalence.DriverProductionDuplicate.Controls

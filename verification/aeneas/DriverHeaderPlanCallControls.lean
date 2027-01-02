import DriverHeaderPlanCallSupply
import DriverHeaderTailControls
import DriverHeaderFormationControls

namespace DriverHeaderPlanCall.Controls
open Aeneas Aeneas.Std Result DriverProductionExtent DriverHeaderShape DriverHeaderTail
open private DriverHeaderTail.Controls.layout DriverHeaderTail.Controls.globals
  DriverHeaderTail.Controls.config DriverHeaderTail.Controls.stage DriverHeaderTail.Controls.payload
  from DriverHeaderTailControls

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev pcLayout := DriverHeaderTail.Controls.layout
private abbrev view := DriverHeaderTail.Controls.globals

-- One local "ab" and one global "foo" in the three-host layout.
private def sample : Measured :=
  { globals := .from (view.globalRows pcLayout.symbols.symtab.global_syms).chunks.flatten
      (by change 1 ≤ Std.Usize.max; scalar_tac)
    localPrefix := 0#usize, count := 1#usize
    localBytes := .from [3#usize] (by scalar_tac)
    globalBytes := .from [4#usize] (by scalar_tac) }

theorem observed : Observed pcLayout view sample :=
  ⟨rfl,rfl,rfl,.cons rfl .nil,.cons rfl .nil⟩

-- Empty chunks cost nothing. Each occurrence of an empty name still
-- costs one byte. Swapping the outer chunks preserves the total.
theorem orderMatters (sym : bald_output_header_layout.bald_elf_abi.Sym) :
    let v : Symbol := (sym,Slice.new _)
    let cs := [[v],[],[v,v]]
    Depths (.from [1#usize,0#usize,2#usize] (by scalar_tac)) cs ∧
    ¬ Depths (.from [2#usize,0#usize,1#usize] (by scalar_tac)) cs := by
  refine ⟨.cons rfl (.cons rfl (.cons rfl .nil)),?_⟩
  intro h
  have first := congrArg List.head? (depths h)
  exact absurd (show (some 2 : Option Nat) = some 1 from first) (by decide)

theorem both (b : Bool) :
    let q := caller pcLayout b sample
    ∃ z, q = request pcLayout view b ∧ DriverHeaderFormation.safe q ∧
      DriverHeaderFormation.form q = ok (z,z.plan.shoff,z.size) ∧
      Joined (DriverHeaderTail.Controls.config b) DriverHeaderTail.Controls.stage
        (work pcLayout view b z DriverHeaderTail.Controls.payload) z.size.val ∧
      z.size.val = (if b then 8552 else 8776) := by
  obtain ⟨z,call,joined,_⟩ := DriverHeaderTail.Controls.both b
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨y,run_,dir,_⟩ := DriverHeaderShape.Controls.possible seed b
  have eq : y = z := Result.ok_injective (run_.symm.trans call)
  subst y
  have h : (request pcLayout view b).Limits :=
    limits rfl rfl (Nat.le_refl _) (Nat.le_refl _) (by cases b <;> decide)
      (fun _ => by cases b <;> decide)
  refine ⟨z,same observed b,?_⟩
  rw [same observed b]
  refine ⟨DriverHeaderFormation.safety h,DriverHeaderFormation.agrees h rfl call,joined,?_⟩
  rw [dir.endFile,dir.offset]
  cases b <;> decide

private def extra := {sample with count := 2#usize}
private def long := {sample with localBytes := .from [4#usize] (by scalar_tac)}

theorem mismatch :
    caller pcLayout false extra ≠ request pcLayout view false ∧
    caller pcLayout false long ≠ request pcLayout view false := by
  constructor
  · intro h
    exact absurd (congrArg Request.locals h) (by decide)
  · intro h
    exact absurd (congrArg Request.localNames h) (by decide)

-- The extra byte fits in alignment padding. Comparing mapping sizes
-- alone would silently accept a different string table.
private def tables (m : Measured) : Option (List Nat) :=
  match (DriverHeaderFormation.form (caller pcLayout false m)).match with
  | .ok (z,off,n) => some [z.tables.symtab_off.val,z.tables.symtab_size.val,
      z.tables.strtab_size.val,off.val,n.val]
  | _ => none

#guard tables sample == some [8200,72,8,8328,8776]
#guard tables extra == some [8200,96,8,8352,8800]
#guard tables long == some [8200,72,9,8328,8776]

#print axioms observed
#print axioms orderMatters
#print axioms both
#print axioms mismatch
end DriverHeaderPlanCall.Controls

import Batteries.Tactic.OpenPrivate
import DriverHeaderShapeControls
import DriverHeaderRowsBase
import DriverHeaderTail

/-! Exercise a common layout with the PC hosts, a local name, a global
name and a live input placement. This tests the tail slice on both
commands independently of the earlier parsing and assignment proofs. -/
namespace DriverHeaderTail.Controls
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent DriverHeaderShape
open DriverHeaderRows.Controls (base)
open private DriverHeaderShape.Controls.sections DriverHeaderShape.Controls.input from DriverHeaderShapeControls
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private def host (s : Step.Section) : HeaderHandover.From.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
    s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

private def layout : HeaderHandover.Layout (σ := Unit) :=
  let sym : bald_output_header_layout.bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,1#u16,0#u64,0#u64⟩
  { base with
    target := {base.target with arch := .X86_64}
    sections := {base.sections with
      outsecs := ⟨.from (DriverHeaderShape.Controls.sections.map host) (by
        simp [DriverHeaderShape.Controls.sections]; scalar_tac)⟩
      order := ⟨.from [0#u32,1#u32,2#u32] (by scalar_tac)⟩}
    image := {base.image with file_data_end := 8194#u64}
    symbols := {base.symbols with symtab.local_chunks :=
      ⟨.from [.Full (.from [(sym,.from [97#u8,98#u8] (by scalar_tac))] (by scalar_tac))] (by scalar_tac)⟩} }

private def globals : GlobalsOf Unit := ⟨fun _ =>
  ⟨[[(⟨0#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,.from [102#u8,111#u8,111#u8] (by scalar_tac))]],0,
    Nat.zero_le _⟩,fun _ => []⟩
private def payload : Payload Unit := ⟨fun _ => Slice.new _,fun _ => 0#usize⟩

private def config (b : Bool) : BaldStage.Settings :=
  let j := job b
  ⟨j.options.start.bytes,j.options.forced.map (·.bytes),
    j.options.definitions.map (fun a => (a.name.bytes,a.value)),j.gc,j.frameHeader,j.finish,args b⟩

private def stage : BaldStage.Sections :=
  ⟨(sections layout).val, fun f k => if f = 0 ∧ k = 3 then some ⟨1#u32,0#u64⟩ else none,
    [],fun _ => [],[],[],none,[]⟩

theorem both (b : Bool) :
    let r := request layout globals b
    ∃ z, run r = ok z ∧
      let w := work layout globals b z payload
      Joined (config b) stage w z.size.val ∧ Agreement w.tail ∧
      w.shnum.val = (if b then 5 else 7) ∧
      (∀ n, ¬ HeaderPlan.Shaped {w with shnum := word (rowCount {r with strip := !b})} n) ∧
      ¬ Joined (config b) stage {w with notes.build_id := some ⟨0#u32,20#usize⟩} z.size.val := by
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨z,call,dir,le,shape⟩ := DriverHeaderShape.Controls.possible seed b
  have same : BaldStage.SameOptions (config b) (job b) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have off := (DriverHeaderNote.handed (domain b) (hands b) same).1
  let w := work layout globals b z payload
  have joined : Joined (config b) stage w z.size.val := by
    refine ⟨shape _ _ _,le,static layout rfl,off,⟨?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    · intro f k y hit
      simp [stage] at hit
      omega
    · intro _ h; rw [off] at h; contradiction
  refine ⟨z,call,joined,joined.calls,?_,fun n => wrongCount dir _ _ _ n,?_⟩
  · change z.count.val = _
    rw [dir.rows]
    cases b <;> rfl
  · intro bad
    cases bad.id

#print axioms both
end DriverHeaderTail.Controls

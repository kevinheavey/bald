import DriverHeaderNotesBoth
import DriverHeaderTailControls
import Batteries.Tactic.OpenPrivate

namespace DriverHeaderNotesBoth.Controls
open Aeneas Aeneas.Std Result DriverProductionExtent DriverHeaderTail
open private DriverHeaderTail.Controls.layout DriverHeaderTail.Controls.globals
  DriverHeaderTail.Controls.payload from DriverHeaderTailControls

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem distinct : args false ≠ args true ∧
    (job false).finish.strip = .nothing ∧ (job true).finish.strip = .all :=
  ⟨by decide +kernel,rfl,rfl⟩

private def image : DriverNoteCopy.Image :=
  ⟨⟨.from [17#u8,33#u8] (by simp; scalar_tac),2#usize,()⟩⟩

/-- Even a change preserving all five absences is rejected. -/
theorem both (ν : Type) [bald_output_notes.Foreign ν] (b : Bool) :
    let l := DriverHeaderTail.Controls.layout
    l.sections.outsecs.val.length = 3 ∧
    ∃ z, run (request l DriverHeaderTail.Controls.globals b) = ok z ∧
      let w := work l DriverHeaderTail.Controls.globals b z DriverHeaderTail.Controls.payload
      w.shnum.val = (if b then 5 else 7) ∧ Consumes l w ∧
      bald_output_notes.write_notes (σ := ν) image w.notes w.own = ok image ∧
      (¬ Consumes l {w with notes.lld := !w.notes.lld}) ∧
      ∀ property size, DriverNoteCopy.fromLayout l property size (by rfl) ≠
        some (ok {w.notes with build_id := some ⟨0#u32,20#usize⟩}) := by
  obtain ⟨z,call,joined,_,count,_⟩ := DriverHeaderTail.Controls.both b
  have h := consumes (by rfl) joined
  refine ⟨by rfl,z,call,count,h,(h.write ν image).1,h.reject ?_,?_⟩
  · intro eq
    have same := congrArg bald_output_notes.NoteLayout.lld eq
    exact (Bool.not_eq_self DriverHeaderTail.Controls.layout.target.lld).mp same.symm
  · intro property size changed
    have eq := (h.decoded property size).symm.trans changed
    have bid := congrArg bald_output_notes.NoteLayout.build_id (Result.ok.injEq.mp (Option.some.inj eq))
    rw [h.id] at bid
    contradiction

#print axioms distinct
#print axioms both
end DriverHeaderNotesBoth.Controls

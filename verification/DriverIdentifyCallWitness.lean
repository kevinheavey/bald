import DriverIdentifyCall
import DriverFinishWitness
import DriverWitness

namespace DriverIdentifyCall.Witness
variable {files : CoreLink.Files} {args : List String} {program : SystemLink.Meaning.Selection}
open DriverFinish DriverFinish.Witness LinkReference.Equivalence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exercise the disabled call after a Ready write for any Linked input.
The earlier stages are DriverWitness's model functions. -/
theorem reachable (linked : Linked DriverWitness.meanings files args program) :
    let s := driven (install DriverWitness.calls (fun _ => none))
    ∃ extra kept x t l b,
      Ready s DriverWitness.meanings files args program extra kept x t l ∧
      s.write x t l = some b ∧ s.finish x l b = some b := by
  obtain ⟨r,good⟩ := JoinWitness.selects linked
  have same := JoinWitness.asks_one linked.2.1 good.asks
  refine ⟨r.extra,fun _ => true,DriverWitness.programOf r,r,((),()),r.own,?_,
    DriverWitness.writes (DriverWitness.programOf r) r ((),()),rfl⟩
  refine ⟨⟨linked,?_,?_⟩,rfl,?_,rfl⟩
  · rw [same]; exact good.allowed
  · exact ⟨⟨_,_,good⟩,by rw [same]; rfl,rfl⟩
  · rw [same]; exact good.enough

/-- The fixed call changes the ELF witness, including the last
byte of the descriptor. No successful read or copy is postulated. -/
theorem changed :
    ∃ out, call (some hex.payload) own = some out ∧ LinkFinish.Extends own out ∧
      out.extract 360 364 = hex.payload ∧ out ≠ own := by
  obtain ⟨x,r,d,_⟩ := dedicated
  have prep : Prepared own (request (some ⟨false,hex⟩)) := ⟨x,1,r,d⟩
  have eq := (agrees prep).trans (writer_eq _ _)
  obtain ⟨out,run,ext,inside⟩ := enabled d
  refine ⟨out,eq.trans run,ext,inside,?_⟩
  intro same
  rw [same] at inside
  exact (by decide +kernel : own.extract hex.descriptor (hex.descriptor + hex.payload.size) ≠ hex.payload) inside

example : writer (some ⟨true,hex⟩) .empty = some .empty := rfl
example : call none .empty = some .empty := rfl
example : call (some hex.payload) .empty = none := by decide +kernel

-- Keep the image abstract so checking the failed guard does not reread own.
private theorem wrongWidth {b : ByteArray} {x r} (d : Dedicated b hex x 1 r) :
    call (some ⟨#[0xde,0xad]⟩) b = none := by
  simp only [call,d.read,Except.toOption,Option.bind_eq_bind,Option.bind_some,d.located.1]
  rfl

example : call (some ⟨#[0xde,0xad]⟩) own = none := by
  obtain ⟨_,_,d,_⟩ := dedicated
  exact wrongWidth d
example : writer (some ⟨false,{ hex with offset := 661 }⟩) own = none := by decide +kernel

/-- Copy beyond the 20-byte cache record, including a zero and both edges. -/
example :
    let bytes : ByteArray := ⟨(Array.replicate 20 0).push 0xfe⟩
    write_build_id ⟨Array.replicate 23 1⟩ (some (1,bytes)) =
      some (ByteArray.mk #[1] ++ bytes ++ ByteArray.mk #[1]) := by decide +kernel

/-- Substitute the dedicated image for the model writer's bytes. This
tests reachability and the finish field, without claiming that the
substituted writer meets the other fields of Correct. -/
noncomputable def fixture : LinkRoutes.Calls DriverWitness.between.types :=
  { DriverWitness.calls with
    extent := fun _ _ _ _ _ => some own.size
    contents := fun _ _ _ _ _ => some ⟨DriverWitness.every own,[]⟩ }

theorem writes (x : LinkRoutes.Program DriverWitness.between.types) (t l) :
    (driven fixture).write x t l = some own := by
  let r : JoinWitness.Run := x.settings
  exact DriverWitness.writes (DriverWitness.programOf { r with own := own }) t l

theorem stamped (linked : Linked DriverWitness.meanings files args program) :
    let s := driven (install fixture (fun _ => some hex.payload))
    ∃ extra kept x t l out,
      Ready s DriverWitness.meanings files args program extra kept x t l ∧
      s.write x t l = some own ∧ s.finish x l own = some out ∧
      LinkFinish.Extends own out ∧ out ≠ own := by
  obtain ⟨extra,kept,x,t,l,_,ready,_,_⟩ := reachable linked
  obtain ⟨out,run,ext,_,different⟩ := changed
  exact ⟨extra,kept,x,t,l,out,⟨ready.chose,ready.scanned,ready.enough,ready.placed⟩,
    writes x t l,run,ext,different⟩

#print axioms stamped
#print axioms reachable
#print axioms changed
end DriverIdentifyCall.Witness

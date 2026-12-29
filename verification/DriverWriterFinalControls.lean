import DriverWriterFinalPost

namespace LinkReference.Equivalence.DriverWriterFinal.Controls

private def pilot : Flags := ⟨false,false,false,false,false,false,false,false⟩
private def ops : Effects :=
  ⟨fun _ => some ⟨#[2]⟩,fun b => some (b.push 3),fun _ => none,fun _ => some ⟨#[4]⟩⟩

/-- With raw output, a requested index alone cannot run after conversion.
A separate file can. Either import-library switch still matters when
output_final_at_write holds, and a plugin can change the apparent result. -/
theorem branches :
    let initial := some (ByteArray.mk #[1])
    let run := fun f => afterWrite f ops initial
    run pilot = initial ∧
    run {pilot with gdbIndex := true} = some ⟨#[1,3]⟩ ∧
    run {pilot with raw := true, debugNames := true} = some ⟨#[2]⟩ ∧
    run {pilot with raw := true, separate := true} = some ⟨#[2,3]⟩ ∧
    run {pilot with inImplib := true} = none ∧
    run {pilot with outImplib := true} = none ∧
    ({pilot with plugin := true} : Flags).finalAtWrite = true ∧
    run {pilot with plugin := true} ≠ initial ∧
    afterWrite {pilot with plugin := true} ops none = none := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro same
  have bad : (4 : UInt8) = 1 :=
    Option.some.inj (congrArg (fun b : ByteArray => b.data[0]?) (Option.some.inj same))
  contradiction

#print axioms branches
end LinkReference.Equivalence.DriverWriterFinal.Controls

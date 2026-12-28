import LinkEvaluate
import DriverStaticLate
import DriverFileNoFramesTests

/-! The same RET input, placement and mapped PT_GNU_EH_FRAME in both cases.
Only the count word changes. The spare row points outside the load. -/
namespace LinkReference.Equivalence.DriverOwesJoin.StaticLateTests
open SystemLink.Meaning DriverFileNoFrames.Tests

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

def sample (f : File) : Case := ⟨program true false,places false,f⟩

def expected : SystemLink.View :=
  let codeLoad : Relr.Mapping.Segment := ⟨1,0,base,204,204⟩
  let table : Relr.Mapping.Segment := ⟨0x6474e550,176,base+176,20,20⟩
  { machine := .x86, kind := 2, start := base+196, segments := [codeLoad,table]
    access := [(codeLoad,5,4096),(table,4,4)], physical := [(codeLoad,base),(table,base+176)]
    tags := [], interp := none, entries := [], sites := {}, versions := [], optional := [], own := [] }

theorem viewed : SystemLink.View.read (image 0 0) .x86 (places false).startup = .ok expected := by
  kernel_rfl

def good : Case := sample ⟨_,_,(SystemLink.View.read_sound viewed).1,_,rfl⟩

theorem read : File.open (image 0 0) good.places.startup = .ok good.file := by
  unfold File.open
  split
  · rename_i v ok
    cases viewed.symm.trans ok
    rfl
  · rename_i e err
    cases viewed.symm.trans err

private theorem zero : DriverFileNoFrames.ZeroCount (image 0 0) := by
  intro s found off mapped
  have checks : (LinkReference.segments (image 0 0)).find? (·.kind == 0x6474e550) =
      some ⟨0x6474e550,176,base+176,20,20⟩ ∧
      Relr.Mapping.mapRange (LinkReference.segments (image 0 0)) (image 0 0).size
        (base+176) 20 = some 176 ∧ Relr.Elf.number (image 0 0) (176+8) 4 = 0 := by decide +kernel
  cases Option.some.inj (checks.1.symm.trans found)
  cases Option.some.inj (checks.2.1.symm.trans mapped)
  exact checks.2.2

theorem facts : StaticLate good (image 0 0) := by
  have inputs : DriverFileNoFrames.Absent (program true false) := by
    intro i lt
    change i < 1 at lt
    rw [show i = 0 by omega]
    rfl
  have headers : DriverOpenStatic.Headers (image 0 0) := by
    refine ⟨⟨?_,?_,?_,.inl ?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel
  -- Reduce the placement lookup once for all checks over the present sections.
  have present : good.present = [(0,base+196)] := by
    simp [Case.present,good,sample,program,places,List.range_succ,Std.HashMap.getElem?_insert]
    decide +kernel
  have listed : good.listed = true := by
    rw [Case.listed,present]
    change (_ == (places false).base.size) = true
    simp [places,Std.HashMap.size_insert]
  have required : good.required = true := by
    simp [Case.required,good,sample,program,places,code,Std.HashMap.contains_insert]
  have enters : good.enters = true := by
    simp [Case.enters,Case.link,good,sample,program]
  have arrays : noArrays good = true := by
    simp [noArrays,Case.arrays,good,sample,places,program,List.range_succ]
    decide +kernel
  refine ⟨⟨listed,?apart,required,enters,?_,?_,?_,?_,?_⟩,⟨?sections,?_,?_,?slots,?_,?_,?guarded⟩,
    ⟨0,rfl⟩,rfl,rfl,rfl,rfl,.inl (emptyArrays arrays),.inr ⟨inputs,headers,zero⟩,?_,?_⟩
  case apart => rw [Case.apart,present]; decide +kernel
  case sections => rw [Case.sections,present]; decide +kernel
  case slots => rw [Case.slots,present]; decide +kernel
  case guarded => rw [Case.guarded,present]; decide +kernel
  all_goals decide +kernel

theorem enabled : good.options.frameHeader = true ∧
    good.view.unwind good.bytes = some (base+200,#[]) ∧ ¬ Static good ∧ Five good := by
  refine ⟨rfl,?_,fun h => Bool.noConfusion h.disabled,facts.five read⟩
  obtain ⟨f,opened,rows,_⟩ := DriverFileNoFrames.Tests.witness
  cases Except.ok.inj (opened.symm.trans read)
  exact rows

theorem strayRow : ∃ f, File.open (image 1 0) (places false).startup = .ok f ∧
    f.view.unwind f.bytes = some (base+200,#[(base+196,base+240)]) ∧
    Delivers .unwinding ⟨program false false,places false,f⟩ ∧ ¬ Five (sample f) := by
  obtain ⟨f,opened,rows,off,bad⟩ := stray
  exact ⟨f,opened,rows,off,fun h => bad h.2.2.2.1⟩

#print axioms enabled
#print axioms strayRow
end LinkReference.Equivalence.DriverOwesJoin.StaticLateTests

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
  kernel_rfl

private theorem zero : DriverFileNoFrames.ZeroCount (image 0 0) := by
  intro s found off mapped
  have segment : (LinkReference.segments (image 0 0)).find? (·.kind == 0x6474e550) =
      some ⟨0x6474e550,176,base+176,20,20⟩ := by decide +kernel
  cases Option.some.inj (segment.symm.trans found)
  have pos : Relr.Mapping.mapRange (LinkReference.segments (image 0 0)) (image 0 0).size
      (base+176) 20 = some 176 := by decide +kernel
  cases Option.some.inj (pos.symm.trans mapped)
  decide +kernel

attribute [local cbv_eval] Std.HashMap.toList_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.size_emptyWithCapacity Std.HashSet.contains_emptyWithCapacity
  Std.HashMap.getElem?_insert Std.HashMap.size_insert Std.HashMap.contains_insert
  Std.HashMap.contains_emptyWithCapacity

theorem facts : StaticLate good (image 0 0) := by
  have inputs : DriverFileNoFrames.Absent (program true false) := by
    intro i lt
    change i < 1 at lt
    rw [show i = 0 by omega]
    rfl
  have headers : DriverOpenStatic.Headers (image 0 0) := by
    refine ⟨⟨?_,?_,?_,.inl ?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨0,rfl⟩,rfl,?_,?_,rfl,
    .inl (emptyArrays ?_),.inr ⟨inputs,headers,zero⟩,?_,?_⟩
  case refine_1 =>
    unfold Case.listed
    change (_ == (places false).base.size) = true
    conv => lhs; rhs; unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]
    decide_cbv
  all_goals decide_cbv

theorem enabled : good.options.frameHeader = true ∧
    good.view.unwind good.bytes = some (base+200,#[]) ∧ ¬ Static good ∧ Five good := by
  refine ⟨rfl,?_,fun h => Bool.noConfusion h.disabled,facts.five read⟩
  decide +kernel

theorem strayRow : ∃ f, File.open (image 1 0) (places false).startup = .ok f ∧
    f.view.unwind f.bytes = some (base+200,#[(base+196,base+240)]) ∧
    Delivers .unwinding ⟨program false false,places false,f⟩ ∧ ¬ Five (sample f) := by
  obtain ⟨f,opened,rows,off,bad⟩ := stray
  exact ⟨f,opened,rows,off,fun h => bad h.2.2.2.1⟩

#print axioms enabled
#print axioms strayRow
end LinkReference.Equivalence.DriverOwesJoin.StaticLateTests

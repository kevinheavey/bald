import DriverReadJoinControls

/-! Exercise each raw snapshot before binding can distinguish the successful,
duplicate-definition and missing-definition commands. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open DriverGnuDomain DriverPositiveExample DriverUnifiedScope
open DriverProductionCarry (Kept keep)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def sampleReader (par : bald_par.Par) (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
    bald_output_apply_types.bald_input_origin.Origin) : Reader Sample.World (Kept Sample.World) :=
  ⟨par,Sample.storage,none,keep (fun _ => ⟨⟨1#u32,by decide⟩⟩),origin⟩

theorem contracts (wide : System.Platform.numBits = 64) (par origin) :
    Contracts (sampleReader par origin) :=
  ⟨wide,rfl,Sample.layouts,Sample.relas,Sample.ids,Sample.blames wide⟩

#print axioms contracts
variable (wide : System.Platform.numBits = 64) (par : bald_par.Par)
  (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
    bald_output_apply_types.bald_input_origin.Origin)
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (DriverProductionRoot.Bald.Types i (Kept Sample.World)))

include wide in
theorem snapshots (k : InputKind) :
    Success (sampleReader par origin) (command settings) i tail (snapshot k) true
      ["a.o","b.o"] (settings (DriverStripParity.state true ["a.o","b.o"])) := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  exact gnu settings _ (contracts wide par origin) i tail
    (DriverUnifiedScope.raw (DriverUnifiedScope.inhabited k)) (ready k)

include wide in
theorem duplicate :
    Success (sampleReader par origin) (command settings) i tail PC.files false
      ["a.o","b.o","a.o"] (settings (DriverStripParity.state false ["a.o","b.o","a.o"])) := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  apply gnu settings _ (contracts wide par origin)
  · refine ⟨false,["a.o","b.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide +kernel,by decide +kernel,rfl,PC.first,rfl,DriverGnuDomain.caller⟩
    · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,rfl,DriverGnuDomain.callee⟩
    · exact ⟨by decide +kernel,by decide +kernel,rfl,PC.first,rfl,DriverGnuDomain.caller⟩
  · intro n h
    match n with
    | 0 => exact ready .caller 0 (by decide)
    | 1 => exact ready .caller 1 (by decide)
    | 2 => exact ready .caller 0 (by decide)
    | n+3 => simp at h

theorem missing (k : InputKind) : ¬ Ready (snapshot k) ["a.o","absent.o"] := by
  intro good
  obtain ⟨b,_,read,_⟩ := good 1 (by decide)
  have absent : (snapshot k).read "absent.o" = none := by cases k <;> rfl
  change (snapshot k).read "absent.o" = some b at read
  rw [absent] at read
  contradiction

theorem noSuccess (k : InputKind) (x : BaldStage.Settings) :
    ¬ Success (sampleReader par origin) (command settings) i tail (snapshot k) true
      ["a.o","absent.o"] x := by
  rintro ⟨_,batch,_⟩
  apply missing k
  intro n h
  obtain ⟨b,f,_,read,good,_⟩ := batch.each n h
  exact ⟨b,f,read,good⟩

open DriverProductionMaterialize (kept kept_map)
open DriverProductionRoot (Raw Inputs)

include wide tail in
theorem skipMiddle :
    ∃ us : Inputs (BaldStage.Parsed (Kept Sample.World)),
      Batch (sampleReader par origin) (command settings) i PC.files
        (settings (DriverStripParity.state false ["a.o","b.o","a.o"])) ["a.o","b.o","a.o"] us ∧
      (kept us [true,false,true]).map (fun (j,u) => (j,u.path)) = [(0,"a.o"),(2,"a.o")] := by
  obtain ⟨us,built,_⟩ := duplicate wide par origin settings i tail
  refine ⟨us,built,?_⟩
  rw [← kept_map Raw.path us [true,false,true] 0,built.names]
  rfl

#print axioms snapshots
#print axioms duplicate
#print axioms missing
#print axioms noSuccess
#print axioms skipMiddle
end LinkReference.Equivalence.DriverReadJoin

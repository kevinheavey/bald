import DriverPcToPlacedFrame
import DriverPcPlacedControls

/-! GNU PC32 at the address placement boundary. The two commands
differ in requests for the final symbol table. Both use the same
returned Bin, all six physical placement rows and one assigned job.
This is a normal-path statement about the serial projections. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

open DriverPcFinalBin (Returned)
open DriverPcRetention (Feed)
open DriverPlacedWord (sections Frame)
open DriverAppliedWord (CopySite)
open HeaderHandover (Layout)

section
variable {σ β : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]

/-- Use the concrete command result of DriverPcLast.pc. The header and
copy seeds supply only the other fields of their Rust projections. -/
theorem pc (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (feed : Feed)
    (initial : BaldStage.Sections) (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ out rows b data text, ∃ job : CopySite β,
      Run PC.program out rows ∧
      (DriverPcMetadata.interval DriverPcMetadata.site out rows).bind
        (DriverPcLast.resume DriverPcMetadata.site true false) = some b ∧
      b.outsecs = out ∧ b.placements = rows ∧
      Placed b x seed feed data ∧ (∀ strip, Selected strip b) ∧
      job.out.len.val = data.finish ∧ data.finish ≤ 593920 ∧
      ∀ still protect, Frame x seed initial still protect
        (sections initial b.outsecs b.placements) data text job := by
  obtain ⟨_,_,_,_,out,rows,b,run,_,_,_,_,call,tail,same,kept,ready⟩ := DriverPcLast.pc
  obtain ⟨data,p⟩ := returned (by rw [same,kept]; exact run) ready x seed feed
  obtain ⟨_,_,_,_,text,job,f⟩ := frame p initial blank
  have loc := (f false true).location
  exact ⟨out,rows,b,data,text,job,run,call,same,kept,p,selected tail,loc.extent,loc.text.small,f⟩

/-- A one-byte shift cannot be another copy site for this assigned
storage. This compares actual job offsets without fixing a file base. -/
theorem uniqueStart {data : BaldStage.Addresses} {t u : DriverPlacedWord.Host}
    {j k : CopySite β} (left : DriverPlacedWord.Located data t j)
    (right : DriverPlacedWord.Located data u k) :
    k.job.output.start.val = j.job.output.start.val ∧
    k.job.output.start.val ≠ j.job.output.start.val + 1 := by
  have eq := Option.some.inj (left.text.found.symm.trans right.text.found)
  subst u
  rw [left.jobFile,right.jobFile]
  omega

end

local instance : bald_output_header_layout.Foreign Unit := by
  constructor <;> intros <;> exact Unit
local instance : bald_output_content_validate.Foreign Unit := by
  constructor <;> exact Unit

private def unused : DriverProductionApplyTables.Copy.Output (σ := Unit) :=
  ⟨.from [] (by scalar_tac),0#u64,0#u32,none,0#u64,0#u64,0#u64,0#u64,
    0#u64,0#u64,0#u16,0#u16,(),false,(),()⟩

/-- Closed witness. The GNU decision is independent of the lazy feed
thunk. Real presence of both zero-size contributions follows from Fed. -/
theorem live :
    let initial : BaldStage.Sections := ⟨[],fun _ _ => none,[],fun _ => [],[],[],none,[]⟩
    let seed := DefaultStage.alone [] 4096 0
    ∃ b data text, ∃ job : CopySite Unit,
      Placed b DriverPcPlaced.Controls.blank seed (fun _ _ => false) data ∧
      Selected false b ∧ Selected true b ∧
      read b 1 1 = some (ok (some 0#u32),8) ∧
      read b 1 1 ≠ some (ok (some 0#u32),7) ∧
      data.headers = 288 ∧ data.finish = job.out.len.val ∧
      ∀ still protect, Frame DriverPcPlaced.Controls.blank seed initial still protect
        (sections initial b.outsecs b.placements) data text job := by
  intro initial seed
  obtain ⟨_,_,b,d,t,j,_,_,_,_,p,sel,eq,_,f⟩ := pc DriverPcPlaced.Controls.blank seed (fun _ _ => false) initial unused
  exact ⟨b,d,t,j,p,sel false,sel true,(six p.2.1).2.2.2.1,(reject p.2.1).1,
    (storageSizes p).2.2.2.2.2.1,eq.symm,f⟩

#print axioms pc
#print axioms uniqueStart
#print axioms live
end DriverPcToPlaced

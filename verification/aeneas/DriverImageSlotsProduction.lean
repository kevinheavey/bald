import DriverGotFallbackProduction
import DriverImageSlotsInventory

/-! Connect the GNU collect return to the slot argument of shape on the
writer's own round. The caller still owes the raw scan projection. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverImageSlots
open DriverProductionSlots SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample DriverProductionObserve
open bald_layout_ifunc_aliases.bald_got_types
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {σ : Type} [Foreign σ] [Calls σ]
  {τ : Type} [bald_layout_ifunc_aliases.Foreign τ] [bald_layout_ifunc_aliases.ForeignCalls τ]
  {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {prep : DriverProductionObserve.Prepared c x us} {a : R} {d : D}

/-- The per-file returns, collected table, logical inventory, assigned
bases and alias sweep refer to the same layout round. -/
theorem production (out : DriverProductionObserve.Output r prep a d)
    (place : T.Shape → T.Addresses → SystemLink.Meaning.Places)
    (p : BaldStage.Program σ) (jobs : Jobs σ)
    (flags : Slice Std.U8) (parallel hasIfuncs : Bool) (schedule : Scheduled p jobs flags false)
    (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (backing : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (o : bald_layout_ifunc_aliases.origins.Origins (σ := τ))
    {U : Type} (inst : core.ops.function.Fn U Std.U32 Bool) (imported : U)
    (chosen : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
      PC.program.link.source.files.toList.map (·.bytes))
    (changes : Section → Nat → Bool)
    (table : T.Slots → GotTable)
    (install : ∀ (xs : Slice Scan) t, batch jobs p.files.length = some xs.val →
      DriverGotFallback.collect inst imported files o flags false parallel hasIfuncs xs =
        some (ok (.Ok (),t)) → (scan out).map table = some t)
    (decode : bald_layout_ifunc_aliases.bald_got_key.GotEntry × Std.U64 → SystemLink.Slot × SystemLink.Key)
    {extra start} (allowed : PC.program.allows extra = true)
    (empty : (assigned out place).startup = some (start,start))
    (headers : DriverOpenStatic.Headers out.jobs.image) :
    let got := table out.plan.slots
    let logical := inventory decode got.entries.val
    (∃ xs : Slice Scan, batch jobs p.files.length = some xs.val ∧
      DriverGotFallback.collect inst imported files o flags false parallel hasIfuncs xs =
        some (ok (.Ok (),got)) ∧ NoDemand xs.val got) ∧
    got.entries.val = [] ∧ logical = {} ∧
    logical.Enough (PC.program.grown extra) changes
      (fun s => (assigned out place).base[s]?.isSome) ∧
    r.checked d = .ok out.jobs.image ∧
    ∃ f, File.open out.jobs.image (assigned out place).startup = .ok f ∧
      f.bytes = out.jobs.image ∧
      (⟨PC.program.grown extra,assigned out place,f⟩ : Case).slots = true := by
  obtain ⟨xs,ran,_,_,merged,quiet,enough⟩ := DriverGotFallback.scheduled p jobs flags
    false parallel hasIfuncs schedule files backing o inst imported PC.program domain chosen changes
  have eq := install xs initial ran merged
  rw [scan,out.plan.hscan,Option.map_some] at eq
  have actual := Option.some.inj eq
  rw [← actual] at merged quiet
  obtain ⟨logical,served⟩ := placed allowed (assigned out place) enough decode quiet.entries
  exact ⟨⟨xs,ran,merged,quiet⟩,quiet.entries,logical,served,opened out place allowed empty headers⟩

#print axioms production
end LinkReference.Equivalence.DriverImageSlots

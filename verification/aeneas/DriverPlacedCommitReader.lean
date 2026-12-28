import DriverPlacedCommitRow
import DriverPlacedCommitTarget
import DriverDeliveredHeaders

/-! Each reader opens the bytes looked up at the destination. Its LOAD
list supplies visibility. Neither its placements nor an entry in the
reference layout determine the address of the field. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverAppliedWord DriverPlacedWord DriverCommittedField DriverProductionPublish
open LinkRoutes DriverJobJoin FieldsWritten SystemLink SystemLink.Meaning
open LinkReference.Equivalence.DriverPositiveExample
open DriverDeliveredHeaders DriverProductionOutcome
namespace DriverPlacedCommit

variable {β σ L : Type} [bald_output_content_validate.Foreign β] [Foreign σ] [ForeignCalls σ]
  {a : BaldStage.Addresses} {t : Host} {site : CopySite β}
  {look : Lookups L} {l : L} {S : Section (σ := σ)} {w : Std.U64} {u : Slice Std.U8}

structure Seen (a : BaldStage.Addresses) (t : Host) (w : Std.U64)
    (u : Slice Std.U8) (c : Case) : Prop where
  visible : Visible a c
  whole : Stored c t.addr.val u.val
  position : c.near (t.addr.val+3) 4 = some (t.offset.val+3)
  number : c.number (t.addr.val+3) 4 = some 1
  stable : c.file.still (t.addr.val+3) 4 = true
  target : c.leads (t.addr.val+3) = some w.val
  accepted : ∀ part, FieldMeans.Reaches c 0 part rel w.val →
    c.field t.addr.val 0 part rel DriverFieldTransfer.pc = some (3,4)

def ReadAt (out : Publish.Disk) (path : String) (a : BaldStage.Addresses)
    (t : Host) (w : Std.U64) (u : Slice Std.U8) (b : ByteArray) : Prop :=
  ∀ data, out path = some data → ∀ point : Nat,
    ∃ f, File.open data (some (point,point)) = .ok f ∧ f.bytes = b ∧
      f.view.start = a.entry ∧ f.view.tags = [] ∧ f.view.entries = [] ∧
      f.view.segments.filter (·.kind == 1) = a.loads.map LinkReference.Program.segment ∧
      (∀ part, (Case.mk PC.program (bases t.addr.val) f).field t.addr.val 0 part rel
        DriverFieldTransfer.pc = some (3,4)) ∧
      ∀ program places, Seen a t w u ⟨program,places,f⟩

theorem visible {c : Case}
    (loads : c.view.segments.filter (·.kind == 1) = a.loads.map LinkReference.Program.segment) :
    Visible a c := by
  intro p mp
  have mem : p.segment ∈ c.view.segments.filter (·.kind == 1) := by
    rw [loads]
    exact List.mem_map_of_mem mp
  exact (List.mem_filter.mp mem).1

theorem stable {f : SystemLink.Meaning.File} (tags : f.view.tags = []) (entries : f.view.entries = [])
    (addr len : Nat) : f.still addr len = true := by
  unfold File.still View.writes
  rw [tags,entries]
  split <;> rfl

theorem reader (h : Emitted a t site look l S w u) {rest tables headers : Stores}
    {n : Nat} (room : a.finish ≤ n)
    (away : ∀ z ∈ rest, z.1 < t.offset.val ∨ t.offset.val + 8 ≤ z.1)
    (apart : Apart (stages (content t u rest) [] tables headers))
    (bounds : DriverFreshZeros.Bounded n (stages (content t u rest) [] tables headers))
    {ts log b} (exec : DriverAppliedJobs.applyJobs (queue (content t u rest) [] tables headers)
      (zeros n) ts = some (log,b))
    {out path working} (named : Named out working path a t.offset.val b) :
    ReadAt out path a t w u b := by
  intro data found point
  obtain ⟨f,opened,eq,_,start,tags,entries,loads⟩ := named.2.2.2 data found point
  have same := eq.trans (Option.some.inj (found.symm.trans named.1))
  suffices all : ∀ program places, Seen a t w u ⟨program,places,f⟩ by
    refine ⟨f,opened,same,start,tags,entries,loads,?_,all⟩
    intro part
    apply (all PC.program (bases t.addr.val)).accepted
    rw [h.target]
    exact reaches _ _ _ _ rfl
  intro program places
  let c : Case := ⟨program,places,f⟩
  have seen : Visible a c := visible loads
  have len : (zeros n).size = n := Array.size_replicate
  obtain ⟨stored,num,check⟩ := h.read seen (initial := zeros n) (by rw [len]; exact room)
    (before := []) (rest := rest) (one := content t u rest) (ts := ts) (log := log)
    rfl away apart (by rw [len]; exact bounds)
    (by rw [show c.bytes = b from same]; exact exec)
  have still := stable tags entries (t.addr.val+3) 4
  refine ⟨seen,stored,?_,num,still,?_,?_⟩
  · exact Relr.Mapping.mapRange_subrange f.read.layout (h.location.text.near seen)
      3 4 (by decide) (by decide)
  · change c.leads _ = _
    rw [Case.leads,Case.displacement,num,Option.map_some,Option.map_some,h.target]
    have := h.location.text.size
    have := h.location.text.low
    rw [show Case.signed 4 1 = 1 by rfl]
    congr 1
    omega
  · intro part reaches
    rw [h.target] at reaches
    exact check part reaches still

#print axioms visible
#print axioms stable
#print axioms reader
end DriverPlacedCommit

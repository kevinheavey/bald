import DriverProductionHeaders
import DriverEntrySymbolField

/-! Interface to the static driver. The caller supplies its projection to
the stage arguments and the correspondence of the last stores to Made.
The extent call and the startup endpoints are independent obligations. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverProductionHeaders
open BaldStage HeaderStage SystemLink.Meaning

/-- A single call, with the same old and new arrays as Stage.headers. -/
def Execution (σ τ : Type) [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
    (par : bald_output_program_headers.bald_par.Par) (x : Settings) (s : BaldStage.Sections)
    (a : Addresses) (old b : ByteArray) : Prop :=
  LayoutStage.Sited s.outputs a ∧ LayoutStage.Alone a ∧
  ∃ w u v, HeaderClaims.Ready τ x w s a old.size ∧
    bytesOf u = old ∧ bytesOf v = b ∧ Made σ τ par w u v

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
  {par : bald_output_program_headers.bald_par.Par} {x : Settings} {s : BaldStage.Sections}
  {a : Addresses} {old b : ByteArray}

theorem Execution.read (run : Execution σ τ par x s a old b) (grows : NoteBytes.Grows σ) :
    Readback a b := by
  obtain ⟨sites,alone,w,u,v,ready,rfl,rfl,made⟩ := run
  rw [size_of] at ready
  exact readback grows sites alone ready made

/-- Existence at the translated boundary, for any contents of a buffer
of the planned length. This does not choose the store lists of Calls. -/
theorem execute (par : bald_output_program_headers.bald_par.Par) (grows : NoteBytes.Grows σ)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    {w : Work} (ready : HeaderClaims.Ready τ x w s a old.size) :
    ∃ b, Execution σ τ par x s a old b ∧ Readback a b := by
  obtain ⟨u,bytes,size⟩ := HeaderClaims.slice_of old ready.mapped
  have set : Settled w s a old.size := ⟨ready.given,sites.files⟩
  obtain ⟨v,made⟩ := (leaves par grows set (HeaderPlan.gives ready.shaped).1 ready.returns u size).1
  have run : Execution σ τ par x s a old (bytesOf v) :=
    ⟨sites,alone,w,u,v,ready,bytes,rfl,made⟩
  exact ⟨_,run,run.read grows⟩

/-- The reader sees the entry and the complete ordered LOAD list of the
placement, on the very bytes returned by the writers. -/
theorem opened (run : Execution σ τ par x s a old b) (grows : NoteBytes.Grows σ) (point : Nat) :
    ∃ f, File.open b (some (point,point)) = .ok f ∧ f.bytes = b ∧
      f.view.start = a.entry ∧ f.view.tags = [] ∧ f.view.entries = [] ∧
      f.view.segments.filter (·.kind == 1) = a.loads.map LinkReference.Program.segment := by
  have read := run.read grows
  obtain ⟨f,ok,bytes,_,segments,tags,entries⟩ := read.headers.opened point
  refine ⟨f,ok,bytes,(DriverEntrySymbol.opened ok).2.trans read.entry,tags,entries,?_⟩
  rw [segments,LinkReference.segments,List.filter_map,← read.table.loaded]
  rfl

open LinkRoutes
variable {i : Between} {c : Calls i.types}
  {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}

/-- Supply StaticWrite.headers using the stage execution, without asking
the driver to provide facts about a parsed file. -/
theorem staticWrite (settings : i.Settings → Settings) (sections : i.Sections → BaldStage.Sections)
    (addresses : i.Addresses → Addresses) (grows : NoteBytes.Grows σ)
    (extent : ∀ files args p extra kept z t l n,
      Ready (driven c) m files args p extra kept z t l →
      Stage.extent c z l.1 l.2 = some n → n ≤ Relr.Mapping.limit)
    (calls : ∀ files args p extra kept z t l (image old b : ByteArray),
      Ready (driven c) m files args p extra kept z t l →
      Stage.extent c z l.1 l.2 = some old.size →
      Stage.apply c z l.1 l.2 (LinkRoutes.zeros old.size) = some image →
      Stage.rewrite c z l.1 l.2 image = some old →
      Stage.headers c z l.1 l.2 old = some b →
      Execution σ τ par (settings z.settings) (sections l.1) (addresses l.2) old b ∧
        ∃ point, (m.places t l).startup = some (point,point)) :
    DriverStaticOpenFinish.StaticWrite c m := by
  refine ⟨extent,?_⟩
  intro files args p extra kept z t l image old b ready size apply_ rewrite_ last
  obtain ⟨run,start⟩ := calls files args p extra kept z t l image old b ready size apply_ rewrite_ last
  exact ⟨(run.read grows).headers.toFields,start⟩

#print axioms Execution.read
#print axioms execute
#print axioms opened
#print axioms staticWrite
end LinkReference.Equivalence.DriverProductionHeaders

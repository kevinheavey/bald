import DriverDeliveredHeadersProducer
import DriverProductionHeadersControls
import DriverCommittedFieldRoute

/-! Connect the projections to the three actual store lists. A driver
may return a list only for the particular program and placement here.
No equality about the resulting file is part of the contract. -/
namespace DriverDeliveredHeaders
open Aeneas Aeneas.Std LinkRoutes DriverWriters HeaderStage
open LinkReference.Equivalence DriverProductionHeaders
open DriverCommittedField DriverProductionPublish

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
  {par : Par} {w : Work} {sym ns ts hs : Stores}
  {s : BaldStage.Sections} {a : BaldStage.Addresses} {x : BaldStage.Settings}
  {n : Nat}

/-- Recover the universal run required by DriverWriters.headerStores
from individual callee projections. The writer order differs only
by swapping the disjoint front and table stores. -/
theorem serial (g : NoteBytes.Grows σ) (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a)
    (later : ∀ z ∈ sym, w.base.val ≤ z.1)
    (old : Slice U8) (size : old.val.length = n)
    (match_ : ∀ notes tables headers, Projected σ τ par w old sym notes tables headers →
      ns = notes ∧ ts = tables ∧ hs = headers) :
    ∃ new, Made σ τ par w old new ∧
      BaldStage.bytesOf new = write (write (write (BaldStage.bytesOf old) ns) ts) hs := by
  obtain ⟨notes,tables,headers,run,new,made,eq⟩ := produce par g ready sites size later
  obtain ⟨rfl,rfl,rfl⟩ := match_ _ _ _ run
  exact ⟨new,made,eq⟩

theorem preserves {p : DriverWriters.Plan} (rooms : Rooms p s a)
    (g : NoteBytes.Grows σ) (ready : HeaderClaims.Ready τ x w s a p.size)
    (sites : LayoutStage.Sited s.outputs a) (later : ∀ z ∈ sym, w.base.val ≤ z.1)
    (match_ : ∀ old : Slice U8, old.val.length = p.size →
      ∀ notes tables headers, Projected σ τ par w old sym notes tables headers →
      ns = notes ∧ ts = tables ∧ hs = headers) :
    Preserves p.size (ns ++ ts ++ hs) p.metadata := by
  apply headerStores rooms par g ⟨ready.given,sites.files⟩ (HeaderPlan.gives ready.shaped).1 ready.returns ready.mapped
  exact fun old len => serial g ready sites later old len (match_ old len)

variable {i : Between} {c : Calls i.types} {z : LinkRoutes.Program i.types}
  {l : i.Sections × i.Addresses} {one : Content} {frames : Stores}

/-- The producer identifies the actual notes returned with the inputs,
the symbol and directory job, and the front job, at the reached calls.
Only the intermediate buffer used at this invocation is needed. -/
def Records (σ τ : Type) [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
    (par : Par) (w : Work) (sym : Stores) (old : ByteArray)
    (c : Calls i.types) (z : LinkRoutes.Program i.types) (l : i.Sections × i.Addresses) : Prop :=
  ∀ u, BaldStage.bytesOf u = old → ∀ notes tables headers,
    Projected σ τ par w u sym notes tables headers →
    (c.contents z.settings z.files z.binding l.1 l.2).map Content.notes = some notes ∧
    c.tables z.settings z.files z.binding l.1 l.2 = some tables ∧
    c.headers z.settings z.files z.binding l.1 l.2 = some headers

/-- At a reached call the producer contract is equivalent to a single
trace on the actual intermediate slice. Existence of a translated
trace follows from the plan, independently of the driver lists. -/
theorem records_iff (calls : Static (i := i) c z l n one frames ts hs)
    (g : NoteBytes.Grows σ) (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1)
    {u : Slice U8} (size : u.val.length = n) :
    Records (i := i) σ τ par w sym (BaldStage.bytesOf u) c z l ↔
      Projected σ τ par w u sym one.notes ts hs := by
  constructor
  · intro records
    obtain ⟨notes,tables,headers,trace,_⟩ := produce par g ready sites size later
    have match_ := records u rfl _ _ _ trace
    simp only [calls.contents,calls.symbols,calls.front,Option.map_some,Option.some.injEq] at match_
    rwa [match_.1,match_.2.1,match_.2.2]
  · intro trace v eq notes tables headers other
    obtain rfl := sameBytes eq
    obtain ⟨e,t,h⟩ := unique trace other
    rw [calls.contents,calls.symbols,calls.front,Option.map_some,e,t,h]
    exact ⟨rfl,rfl,rfl⟩

def intermediate (n : Nat) (one : Content) (frames : Stores) : ByteArray :=
  write (write (zeros n) one.inputs) frames

/-- The old buffer may have any contents. -/
theorem atPrefix (calls : Static (i := i) c z l n one frames ts hs)
    (g : NoteBytes.Grows σ) (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1)
    {old : ByteArray} (len : old.size = n)
    (recorded : Records (i := i) σ τ par w sym old c z l) :
    Execution σ τ par x s a old (write (write (write old one.notes) ts) hs) := by
  obtain ⟨u,eq,size⟩ := HeaderClaims.slice_of old (len.symm ▸ ready.mapped)
  have match_ := recorded u eq
  simp only [calls.contents,calls.symbols,calls.front,Option.map_some,Option.some.injEq] at match_
  obtain ⟨new,made,result⟩ := serial g ready sites later u (size.trans len) match_
  rw [eq] at result
  exact ⟨sites,alone,w,u,new,len.symm ▸ ready,eq,result,made⟩

/-- The join supplies the permutation of the five jobs. The empty
dynamic slot is still present. The returned image is the one read. -/
theorem executed (calls : Static (i := i) c z l n one frames ts hs)
    (g : NoteBytes.Grows σ) (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1)
    (recorded : Records (i := i) σ τ par w sym (intermediate n one frames) c z l)
    (apart : Apart (stages one frames ts hs))
    {ticks es b} (exec : DriverAppliedJobs.applyJobs (queue one frames ts hs)
      (zeros n) ticks = some (es,b)) :
    Stage.headers c z l.1 l.2 (intermediate n one frames) = some b ∧
    Execution σ τ par x s a (intermediate n one frames) b := by
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  rw [image,DriverJobJoin.static_file one frames ts hs _ joined apart]
  constructor
  · simp only [Stage.headers,calls.contents,calls.symbols,calls.front,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,intermediate]
  · apply atPrefix calls g ready sites alone later _ recorded
    rw [intermediate,DriverExtent.write_size,DriverExtent.write_size]; exact Array.size_replicate

#print axioms serial
#print axioms preserves
#print axioms records_iff
#print axioms atPrefix
#print axioms executed
end DriverDeliveredHeaders

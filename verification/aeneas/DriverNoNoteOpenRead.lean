import DriverNoNoteOpenAdapter
import DriverProductionHeadersOpen

/-! Keep the witness Work until the last step. Execution alone hides
it, so facts about another no-note work would not justify a transfer. -/
namespace DriverNoNoteOpen
open Aeneas Aeneas.Std DriverHeaderTail DriverDeliveredHeaders
open LinkReference.Equivalence DriverProductionHeaders SystemLink.Meaning
open HeaderStage DriverStaticRows
open BaldStage (bytesOf)
open LinkRoutes DriverWriters

def Opens (a : BaldStage.Addresses) (b : ByteArray) : Prop :=
  ∀ point : Nat, ∃ f, File.open b (some (point,point)) = .ok f ∧ f.bytes = b ∧
    f.view.start = a.entry ∧ f.view.tags = [] ∧ f.view.entries = [] ∧
    f.view.segments.filter (·.kind == 1) = a.loads.map LinkReference.Program.segment

variable {x : BaldStage.Settings} {s : BaldStage.Sections} {a : BaldStage.Addresses}
  {w : Work} {n : Nat} {par : Par} {old b : ByteArray} {u v : Slice Std.U8}
  {sym : Stores}

private theorem widthRead (run : Execution Width Bound par x s a old b) :
    Readback a b ∧ Opens a b :=
  ⟨run.read grows,opened run grows⟩

variable {ν : Type} [bald_output_notes.Foreign ν]

/-- The two executions use the same witnesses down to both byte slices.
The calls in the actual execution need no law on the property encoder. -/
theorem read (h : Joined x s w n) (ready : HeaderClaims.Ready Bound x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (size : old.size = n) (before : bytesOf u = old) (after : bytesOf v = b)
    (run : Made ν Bound par w u v) :
    Execution ν Bound par x s a old b ∧ Readback a b ∧ Opens a b := by
  have actual : Execution ν Bound par x s a old b :=
    ⟨sites,alone,w,u,v,size.symm ▸ ready,before,after,run⟩
  exact ⟨actual,widthRead (par := par) (x := x) (s := s)
    ⟨sites,alone,w,u,v,size.symm ▸ ready,before,after,(made h ν).mpr run⟩⟩

/-- Start with any initial bytes of the planned size, before the
producer-to-driver store correspondence or scheduler is known. -/
theorem execute (ν : Type) [bald_output_notes.Foreign ν] (par : Par)
    (h : Joined x s w n) (ready : HeaderClaims.Ready Bound x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (size : old.size = n) (later : ∀ y ∈ sym, w.base.val ≤ y.1) :
    ∃ tables headers u v, bytesOf u = old ∧
      @Projected ν Direct _ direct par w u sym [] tables headers ∧
      @Made ν Direct _ direct par w u v ∧
      bytesOf v = write (write old tables) headers ∧
      Execution ν Bound par x s a old (bytesOf v) ∧
      Readback a (bytesOf v) ∧ Opens a (bytesOf v) := by
  obtain ⟨u,eq,len⟩ := HeaderClaims.slice_of old (size.symm ▸ ready.mapped)
  obtain ⟨t,f,v,_,trace,run,raw,out⟩ := produce h ν par ready sites (len.trans size) later
  rw [eq] at out
  exact ⟨t,f,u,v,eq,trace,raw,out,read h ready sites alone size eq rfl run⟩

#print axioms read
#print axioms execute
end DriverNoNoteOpen

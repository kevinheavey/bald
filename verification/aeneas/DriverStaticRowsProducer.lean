import DriverStaticRows
import DriverDeliveredHeadersProducer

/-! Preserve the exact stores used by delivered, not just the loader's
interpretation of the directory. Neither direction assumes a readback. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std HeaderStage HeaderImage LinkRoutes DriverWriters DriverDeliveredHeaders
open BaldStage (bytesOf)

variable {ν : Type} [bald_output_notes.Foreign ν] {w : Work} {n : Nat}
    {old : Slice Std.U8} {sym ns ts hs : Stores}

/-- A producer observation on the direct callees can be used with
Ready Bound for the same Work, and conversely. -/
theorem projected (st : Static w.tail) (shape : HeaderPlan.Shaped w n) (par : Par) :
    Projected ν Bound par w old sym ns ts hs ↔
      @Projected ν Direct _ direct par w old sym ns ts hs := by
  have ord : Ordered w.tail := ⟨shape.valid,shape.few⟩
  simp only [Projected,writer st ord shape.arch]

/-- Discharge the producer's returns field before executing the writer.
All independent fields of Ready refer to the same w. -/
theorem produce (par : Par) (g : NoteBytes.Grows ν)
    {x : BaldStage.Settings} {s : BaldStage.Sections} {a : BaldStage.Addresses}
    (st : Static w.tail) (given : Given w s a n) (shape : HeaderPlan.Shaped w n)
    (program : Rowed w.layout a n) (labels : Labelled w a) (mapped : n ≤ Std.Usize.max)
    (known : HeaderNote.Known x s w) (sites : LayoutStage.Sited s.outputs a)
    (size : old.val.length = n) (later : ∀ z ∈ sym, w.base.val ≤ z.1) :
    ∃ ns ts hs, @Projected ν Direct _ direct par w old sym ns ts hs ∧
      ∃ new, @Made ν Direct _ direct par w old new ∧
        bytesOf new = write (write (write (bytesOf old) ns) ts) hs := by
  obtain ⟨notes,tables,front,obs,new,h,eq⟩ := DriverDeliveredHeaders.produce par g
    (ready st given shape program labels mapped known) sites size later
  exact ⟨notes,tables,front,(projected st shape par).mp obs,new,(made st shape ν par old new).mp h,eq⟩

#print axioms projected
#print axioms produce
end DriverStaticRows

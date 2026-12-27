import DriverStaticRowsAdapter
import HeaderClaims
import DriverProductionExtentPlan

/-! The returns field of HeaderClaims.Ready at the Work used by the
static producer. The caller still supplies the projection of the two
table options and version lengths from bald-output's TailRequest. No
condition on the contents of emit_relocs or link_order_targets is added. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std Result HeaderStage HeaderImage
open DriverProductionExtent (Request Sized Exact)
variable {w : Work} {n : Nat}

theorem work (st : Static w.tail) (shape : HeaderPlan.Shaped w n) :
    SectionRows.Returns Bound w.tail ∧
    ∃ rows, @bald_output_section_headers.headers Direct direct w.tail w.plan w.tables =
      ok (.Ok rows) ∧ SectionRows.Table w.tail w.plan rows.val := by
  have ord : Ordered w.tail := ⟨shape.valid,shape.few⟩
  exact ⟨returns st ord shape.arch,
    table st ord shape.arch w.plan w.tables (HeaderPlan.gives shape).1.named shape.sources⟩

/-- Transfer the actual writer in the stage, without assuming it ran. -/
theorem made (st : Static w.tail) (shape : HeaderPlan.Shaped w n)
    (ν : Type) [bald_output_notes.Foreign ν] (par : bald_output_program_headers.bald_par.Par)
    (old new : Slice Std.U8) :
    Made ν Bound par w old new ↔ @Made ν Direct _ direct par w old new := by
  have ord : Ordered w.tail := ⟨shape.valid,shape.few⟩
  simp only [Made,writer st ord shape.arch]

/-- The remaining fields are exactly the independent obligations of
the other header stages. The section planner need not supply Returns. -/
theorem ready {x : BaldStage.Settings} {s : BaldStage.Sections} {a : BaldStage.Addresses}
    (st : Static w.tail) (given : Given w s a n) (shape : HeaderPlan.Shaped w n)
    (program : Rowed w.layout a n) (labels : Labelled w a) (mapped : n ≤ Std.Usize.max)
    (known : HeaderNote.Known x s w) :
    HeaderClaims.Ready Bound x w s a n :=
  ⟨given,shape,program,labels,(work st shape).1,mapped,known⟩

/-- Start further upstream at the extent request, for either strip flag.
The preflight and placement facts here are Request.Ready, independent
of HeaderClaims.Ready. Compute the plan before reading its directory. -/
theorem planned {r : Request} {a : BaldStage.Addresses}
    (st : Static r.tail) (pre : r.Ready a) :
    ∃ z : Sized, DriverProductionExtent.run r = ok z ∧ Exact r z ∧
      ∀ notes own layout,
        let actual := z.work r notes own layout
        SectionRows.Returns Bound actual.tail ∧
        ∃ rows, @bald_output_section_headers.headers Direct direct actual.tail actual.plan
          actual.tables = ok (.Ok rows) ∧ SectionRows.Table actual.tail actual.plan rows.val := by
  obtain ⟨z,run,h⟩ := DriverProductionExtent.plan pre
  exact ⟨z,run,h,fun notes own layout => work st (h.shaped notes own layout)⟩

#print axioms work
#print axioms made
#print axioms ready
#print axioms planned
end DriverStaticRows

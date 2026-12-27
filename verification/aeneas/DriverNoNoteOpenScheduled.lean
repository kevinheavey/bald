import DriverNoNoteOpenRead
import DriverProductionPublish

/-! The exact record arguments of DriverDeliveredHeaders.executed.
Use just the three consumed projections of Static and the unfolded
Records contract, independently of the runtime transaction graph. -/
namespace DriverNoNoteOpen
open Aeneas Aeneas.Std LinkRoutes DriverWriters DriverProductionPublish
open LinkReference.Equivalence DriverProductionHeaders DriverDeliveredHeaders
open DriverHeaderTail DriverStaticRows HeaderStage DriverJobJoin
open BaldStage (bytesOf)

variable {i : LinkRoutes.Types} {c : Calls i} {z : LinkRoutes.Program i}
  {l : i.Sections × i.Addresses} {one : Content} {frames tables headers sym : Stores}
  {x : BaldStage.Settings} {s : BaldStage.Sections} {a : BaldStage.Addresses}
  {w : Work} {par : Par} {ν : Type} [bald_output_notes.Foreign ν]

/-- Either version of Records specifies the very same calls. No
universal success of the direct section Foreign functions is needed. -/
theorem records {n : Nat} (h : Joined x s w n) (old : ByteArray) :
    (∀ u, bytesOf u = old → ∀ ns ts hs,
      Projected ν Bound par w u sym ns ts hs →
      (c.contents z.settings z.files z.binding l.1 l.2).map Content.notes = some ns ∧
      c.tables z.settings z.files z.binding l.1 l.2 = some ts ∧
      c.headers z.settings z.files z.binding l.1 l.2 = some hs) ↔
    (∀ u, bytesOf u = old → ∀ ns ts hs,
      @Projected ν Direct _ direct par w u sym ns ts hs →
      (c.contents z.settings z.files z.binding l.1 l.2).map Content.notes = some ns ∧
      c.tables z.settings z.files z.binding l.1 l.2 = some ts ∧
      c.headers z.settings z.files z.binding l.1 l.2 = some hs) := by
  simp only [DriverStaticRows.projected h.static h.shaped]

/-- Same five jobs, scheduler events, prefix and final bytes. In
particular there is no extra note job or missing dynamic return. -/
theorem scheduled {plan : Plan}
    (contents : c.contents z.settings z.files z.binding l.1 l.2 = some one)
    (symbols : c.tables z.settings z.files z.binding l.1 l.2 = some tables)
    (front : c.headers z.settings z.files z.binding l.1 l.2 = some headers)
    (h : Joined x s w plan.size) (ready : HeaderClaims.Ready Bound x w s a plan.size)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1)
    (recorded : ∀ u, bytesOf u = write (write (zeros plan.size) one.inputs) frames →
      ∀ ns ts hs, Projected ν Bound par w u sym ns ts hs →
      (c.contents z.settings z.files z.binding l.1 l.2).map Content.notes = some ns ∧
      c.tables z.settings z.files z.binding l.1 l.2 = some ts ∧
      c.headers z.settings z.files z.binding l.1 l.2 = some hs)
    (facts : plan.Facts (groups one [] frames tables headers))
    {ticks es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ticks = some (es,b)) :
    let old := write (write (zeros plan.size) one.inputs) frames
    one.notes = [] ∧ history 1 es = [none] ∧
    history 0 es = one.inputs.map some ++ [none] ∧
    Stage.headers c z l.1 l.2 old = some b ∧
    (∃ u v, bytesOf u = old ∧ bytesOf v = b ∧
      @Projected ν Direct _ direct par w u sym [] tables headers ∧
      @Made ν Direct _ direct par w u v ∧ Made ν Bound par w u v) ∧
    Execution ν Bound par x s a old b ∧ Readback a b ∧ Opens a b := by
  let old := write (write (zeros plan.size) one.inputs) frames
  have len : old.size = plan.size := by
    unfold old
    rw [DriverExtent.write_size,DriverExtent.write_size]
    exact Array.size_replicate
  obtain ⟨u,eq,size⟩ := HeaderClaims.slice_of old (len.symm ▸ ready.mapped)
  obtain ⟨ts,hs,v,trace,raw,m,real,out⟩ := produce h ν par ready sites (size.trans len) later
  have match_ := recorded u eq [] ts hs trace
  simp only [contents,symbols,front,Option.map_some,Option.some.injEq] at match_
  obtain ⟨empty,rfl,rfl⟩ := match_
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  rw [DriverJobJoin.static_file one frames tables headers _ joined facts.apart,empty] at image
  have result : bytesOf v = b := by rw [out,eq,image]; rfl
  refine ⟨empty,DriverAppliedJobs.returns exec (w := []) rfl,?_,?_,
    ⟨u,v,eq,result,raw,real,m⟩,read h ready sites alone len eq result m⟩
  · have first := DriverAppliedJobs.returns exec (i := 0) (w := one.inputs ++ one.notes) rfl
    simpa only [empty,List.append_nil] using first
  · simp only [Stage.headers,contents,symbols,front,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,empty,image]

#print axioms records
#print axioms scheduled
end DriverNoNoteOpen

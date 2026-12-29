import DriverRetryPack
import DriverProductionRetryRoute
import DriverPcWritableRoute

/-! Inspect the same address result on which the finish projection ran.
The surrounding reader still supplies the header id and unrelated fields.
The remainder of assignment must reach finish with the returned sections
and succeed. No preservation premise is needed after that point. -/
open Aeneas Aeneas.Std Result
namespace DriverRetryPack
open DriverProductionRetry DriverAddressPass DriverAddressPass.Route LoadStage
open LinkReference.Equivalence (Between)
open LinkReference.Equivalence.DriverRouteEvidence (Layout noRelaxable_of_scans)
open bald_layout_assign_addresses
open SystemLink.Stages (Setting)

variable {G E D B T A : Type} {tag : D → Option T} {box : D → B}
  {ys : Slice Step.Section} {got : G} {eh : E} {l : Layout}
  {results : List ScanResult}

abbrev Output (G E B : Type) := DriverRetryCopy.Fields Step.Section G E B

def inspect (plan : E → Option A) (clear : G → Bool) (results : List ScanResult)
    (seed : Fields) (r : Output G E B) : Fields × Bool :=
  read (fun s : Step.Section => LayoutPlaces.place (staged s)) plan clear (fun s : ScanResult => s.relaxable_got)
    results seed.image (fun image info generated scans =>
      {seed with image, info, generated, scans}) r

theorem copies (plan : E → Option A) (clear : G → Bool)
    (scans : Collected results l.relaxableGot) (seed : Fields) (header : seed.header = none)
    {r : Output G E B} (run : DriverRetryCopy.Returns tag box ⟨ys.val,got,eh,none⟩ r)
    (plain : plan eh = none) (collected : clear got = collect (fun s : ScanResult => s.relaxable_got) results) :
    Copies l ys (inspect plan clear results seed r).1 ∧ clear r.got = true := by
  have eq := returned (fun s : Step.Section => LayoutPlaces.place (staged s)) plan clear
    (fun s : ScanResult => s.relaxable_got) seed.image
    (fun image info generated scans => ({seed with image, info, generated, scans} : Fields))
    run plain collected
  change Copies l ys (inspect plan clear results seed r).1 ∧
    (inspect plan clear results seed r).2 = true
  unfold inspect
  rw [eq]
  refine ⟨⟨rfl,rfl,rfl,header,scans.written.symm⟩,?_⟩
  exact noRelaxable_of_scans (scans.written ▸ scans.clear : ∀ b ∈ results.map (·.relaxable_got), b = false)

variable {i : Between} {c : LinkRoutes.Calls i.types} {p : LinkRoutes.Program i.types}
  {sel : SystemLink.Meaning.Selection} {input : AddressInputs (σ := Unit)}
  {xs : Slice Step.Section} {ss : List Step.Section} {after : Slice LoadBody.Id}
  {v : alloc.vec.Vec Seg.Segment} {n : Std.Usize}
  {o : _root_.bald_layout_default_addresses.Options} {a : _root_.bald_layout_default_addresses.Addresses}
  {s : Scans} {last : Slice FinishPages.Segment}

/-- Read the scan history of this job and the actual returned aggregate
of each address handle. Leave dispatch, resizing and all other fields
to the existing implementation. -/
structure Source (i : Between) (G E B A : Type) where
  plan : E → Option A
  clear : G → Bool
  history : i.types.Settings → List i.types.Object → i.types.Binding → List ScanResult
  output : i.types.Addresses → Output G E B

def adapter (d : Inputs i) (src : Source i G E B A) : Inputs i :=
  {d with read := fun q fs b u =>
    (inspect src.plan src.clear (src.history q fs b) (d.read q fs b u) (src.output u)).1}

/-- Instantiate finalRound's pack argument for the writable GNU pass.
Use Pass.route so that RELRO may remain enabled. Assignment must
succeed and connect the address handle to the finish execution.
The reader and handled action copies follow by construction. -/
theorem finalRound (kind : sel.options.kind = .exec)
    (site : DriverPcWritable.SiteFields input sel) (pass : DriverPcWritable.Pass sel input xs ys ss after v n o a s last)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit)))
    (low : Low ys)
    (d : Inputs i) (src : Source i G E B A)
    (on : d.handles p.settings p.files p.binding = true)
    (scans : Collected (src.history p.settings p.files p.binding) l.relaxableGot)
    (plain : src.plan eh = none)
    (collected : src.clear got = collect (fun t : ScanResult => t.relaxable_got)
      (src.history p.settings p.files p.binding))
    (still : Bool) (settings : d.setting p.settings = Setting.of sel still)
    (f : i.types.Shape) (framed : LinkRoutes.Stage.frames c p c.first = some f)
    (finish : ∀ r rest w, ordinary.route (σ := Unit) input false
        (over wrap (over DefaultCalls.given xs))
        (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)) writes =
          ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) →
      OrdinaryRoute.Carried input writes (answer a) r →
      ∃ b, c.assign p.settings p.files p.binding f c.first = some b ∧
        DriverRetryCopy.Returns tag box ⟨ys.val,got,eh,none⟩ (src.output b) ∧
        (d.read p.settings p.files p.binding b).header = none) :
    let driver := install (adapter d src) c
    ∃ b, driver.assign p.settings p.files p.binding f driver.first = some b ∧
      Copies l ys ((adapter d src).read p.settings p.files p.binding b) ∧
      src.clear (src.output b).got = true ∧
      LinkRoutes.Stage.addresses driver p driver.first = some b ∧
      driver.next p.settings p.files p.binding driver.first b = none ∧
      LinkRoutes.Stage.Last driver p driver.first ∧ LinkRoutes.Stage.assign driver p = some b := by
  let k := linked (adapter d src) c p on
  obtain ⟨r,rest,w,run,carried⟩ := pass.route site writes
  obtain ⟨b,assigned,ret,header⟩ := finish r rest w run carried
  obtain ⟨copy,bit⟩ := copies src.plan src.clear scans _ header ret plain collected
  have packed : Copies l ys (k.read b) := copy
  have first : First k.setting (k.read b) := by
    change First (d.setting p.settings) _
    rw [settings]
    refine ⟨by simp [Setting.of,kind],by simp [Setting.of,kind],
      packed.staticInfo,packed.generated,?_,?_,.inl packed.header⟩
    · rw [packed.places]
      exact places low
    · rw [packed.flags]
      exact scans.clear
  have address : LinkRoutes.Stage.addresses c p c.first = some b := by
    simp only [LinkRoutes.Stage.addresses,framed,Option.bind_eq_bind,Option.bind_some,assigned]
  exact ⟨b,assigned,packed,bit,address,terminal k b first,
    DriverLastHint.first_last (policy k) first.ordinary address⟩

#print axioms copies
#print axioms finalRound
end DriverRetryPack

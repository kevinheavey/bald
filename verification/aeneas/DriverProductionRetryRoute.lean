import DriverProductionRetry
import DriverProductionRetryScan
import DriverAddressPassRoute

/-! The first prepared pass of a fresh, static GNU link. Relate the
assigned section vector to the same result that the driver will inspect.
There is no last-round, next-hint, post-scan flag or successful route
premise. The interface to the unextracted caller is stated at the
individual return and copy sites. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionRetry
open DriverAddressPass DriverAddressPass.Route LoadStage
open LinkReference.Equivalence (Between)
open SystemLink.Meaning (Selection)
open SystemLink.Stages (Setting)
open LinkRoutes (Program)
open bald_layout_assign_addresses
variable {results : List ScanResult}

namespace Evidence
open LinkReference.Equivalence.DriverRouteEvidence

/-- Other exits of compute on a fresh GNU link. These are input options
and diagnostics, without an assumption on the GOT result. -/
structure Guards (l : Layout) : Prop where
  machine : l.machine = .x86
  gnu : l.lld = false
  optimize : l.optimizeBB = false
  pack : l.packed = false
  branch : l.branchOption = none
  inhibit : l.noInhibit = false
  overlap : l.overlap = none
  report : l.executeOnlyReport = false

theorem settled {l : Layout} (g : Guards l) (scans : Collected results l.relaxableGot) :
    next l = .settled := by
  have clear := noRelaxable_of_scans scans.clear
  simp [next,LinkReference.Equivalence.DriverRouteEvidence.direct,finalChecks,branchToBranch,g.machine,g.gnu,g.optimize,g.pack,g.branch,
    g.inhibit,g.overlap,g.report,clear]

end Evidence

/-- Check every allocated section of the *returned* slice, not just
the ones with contents or the ones visited by the LOAD order. -/
def Low (ys : Slice Step.Section) : Prop :=
  ∀ t ∈ ys.val, t.flags.val.testBit 1 = true → t.addr.val + t.size.val < DriverLastHint.limit

theorem places {ys : Slice Step.Section} (low : Low ys) :
    ∀ t ∈ (ys.val.map (fun s => LayoutPlaces.place (staged s))).toArray,
      t.addr + t.size < DriverLastHint.limit := by
  intro t mem
  simp only [List.mem_toArray,List.mem_map] at mem
  obtain ⟨s,m,rfl⟩ := mem
  unfold LayoutPlaces.place
  split
  · exact low s m (by assumption)
  · decide

variable {sel : Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
  {input : AddressInputs (σ := Unit)} {xs ys : Slice Step.Section}
  {after : Slice LoadBody.Id} {gs : alloc.vec.Vec DefaultCalls.Given.Segment}
  {o : _root_.bald_layout_default_addresses.Options} {a : _root_.bald_layout_default_addresses.Addresses}
  {pair : Stack} {s : Scans} {last : Slice FinishPages.Segment}
  {i : Between} {c : LinkRoutes.Calls i.types} {p : Program i.types}
  {l : LinkReference.Equivalence.DriverRouteEvidence.Layout}

/-- Boundary at the stores into Layout. The optional dynamic and
generated-plan fields and the unwind header id are still supplied by
the caller. The proof does not assume a recount result, a GOT shortcut,
or the absence of wide symbol values. -/
structure Copies (l : LinkReference.Equivalence.DriverRouteEvidence.Layout)
    (ys : Slice Step.Section) (x : Fields) : Prop where
  places : x.image.places = (ys.val.map (fun t => LayoutPlaces.place (staged t))).toArray
  staticInfo : x.info = none
  generated : x.generated = none
  header : x.header = none
  flags : x.scans = l.relaxableGot

theorem first (cmd : Command sel explicit ns) (still : Bool)
    (low : Low ys) (scans : Collected results l.relaxableGot)
    {x : Fields} (copy : Copies l ys x) : First (Setting.of sel still) x := by
  refine ⟨by simp [Setting.of,cmd.kind],by simp [Setting.of,cmd.kind],
    copy.staticInfo,copy.generated,?_,?_,.inl copy.header⟩
  · rw [copy.places]
    exact places low
  · rw [copy.flags]
    exact scans.clear

/-- The assignment caller packs the result of ordinary::route. Its
untranslated remainder must succeed and preserve the observations.
The call to ordinary::route itself follows from Prepared. -/
theorem finalRound (cmd : Command sel explicit ns) (site : Site input sel)
    (prepared : Prepared sel explicit ns xs ys input.order after input.base input.headers_size
      input.headers_apart gs o a pair s last)
    (start : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit)))
    (low : Low ys) (guards : Evidence.Guards l) (scans : Collected results l.relaxableGot)
    (k : Callees c p) (still : Bool) (settings : k.setting = Setting.of sel still)
    (f : i.types.Shape) (framed : LinkRoutes.Stage.frames c p c.first = some f)
    (pack : ∀ r rest w, ordinary.route (σ := Unit) input false
        (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg gs) writes =
          ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) →
      OrdinaryRoute.Carried input writes (answer a) r →
      ∃ b, c.assign p.settings p.files p.binding f c.first = some b ∧ Copies l ys (k.read b)) :
    LinkReference.Equivalence.DriverRouteEvidence.next l = .settled ∧
    ∃ b, LinkRoutes.Stage.addresses c p c.first = some b ∧
      DriverLastHint.Ordinary (policy k).setting ((policy k).report b) ∧
      ((policy k).report b).noRelaxableAddresses = true ∧
      walk (k.read b) = false ∧ step k.setting (k.read b) (k.resize b) = ok .finish ∧
      c.next p.settings p.files p.binding c.first b = none ∧
      LinkRoutes.Stage.Last c p c.first ∧ LinkRoutes.Stage.assign c p = some b := by
  obtain ⟨r,rest,w,run,carried⟩ := routed cmd site prepared start writes
  obtain ⟨b,assigned,copy⟩ := pack r rest w run carried
  have address : LinkRoutes.Stage.addresses c p c.first = some b := by
    simp only [LinkRoutes.Stage.addresses,framed,Option.bind_eq_bind,Option.bind_some,assigned]
  have h : First k.setting (k.read b) := settings.symm ▸ first cmd still low scans copy
  obtain ⟨got,noWalk,finish⟩ := h.finish (k.resize b)
  exact ⟨Evidence.settled guards scans,b,address,h.ordinary,got,noWalk,finish,terminal k b h,
    DriverLastHint.first_last (policy k) h.ordinary address⟩

/-- Start before default-address assignment. Compute the options and
the stack, TLS, segment and note scans from the route inputs. The caller
only supplies a successful translated assign with preserved flags and
the observations of the unextracted stores. -/
theorem fromAssignment (cmd : Command sel explicit ns) (site : Site input sel)
    {ss : List Step.Section} (raw : Input xs input.order after ss)
    (start : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit)))
    (guards : Evidence.Guards l) (scans : Collected results l.relaxableGot)
    (k : Callees c p) (still : Bool) (settings : k.setting = Setting.of sel still)
    (f : i.types.Shape) (framed : LinkRoutes.Stage.frames c p c.first = some f) :
    ∃ o, OrdinaryOptions.Given (link input.base input.headers_size input.headers_apart sel.options.now false) o ∧
      o.lazy = 0#u64 ∧ ∀ a ys, _root_.bald_layout_default_addresses.assign (σ := Unit)
        (over DefaultCalls.given xs) input.order gs o = ok (.Ok a,over DefaultCalls.given ys) →
      ys.val.map (·.flags) = xs.val.map (·.flags) → Low ys →
      (∀ r rest w, ordinary.route (σ := Unit) input false
        (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg gs) writes =
          ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) →
        OrdinaryRoute.Carried input writes (answer a) r →
        ∃ b, c.assign p.settings p.files p.binding f c.first = some b ∧ Copies l ys (k.read b)) →
      ∃ b, LinkRoutes.Stage.addresses c p c.first = some b ∧
        c.next p.settings p.files p.binding c.first b = none ∧
        LinkRoutes.Stage.Last c p c.first ∧ LinkRoutes.Stage.assign c p = some b := by
  obtain ⟨opt,given,lazy,make⟩ := prepare cmd raw input.base input.headers_size input.headers_apart
  refine ⟨opt,given,lazy,?_⟩
  intro result outs assigned flags low pack
  obtain ⟨_,_,_,prepared⟩ := make gs result outs assigned flags
  obtain ⟨_,b,addr,_,_,_,_,stop⟩ :=
    finalRound cmd site prepared start writes low guards scans k still settings f framed pack
  exact ⟨b,addr,stop⟩

#print axioms fromAssignment
#print axioms Evidence.settled
#print axioms places
#print axioms first
#print axioms finalRound
end DriverProductionRetry

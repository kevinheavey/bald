import DriverRefusalChecks

/-! The refusal field of Correct on ordinary static x86-64 inputs.
This is separate from SelectClaim, which assumes a successful reference
link and therefore cannot be used on these commands. -/
namespace LinkReference.Equivalence.DriverRefusal
open SystemLink SystemLink.Meaning DriverProductionMissing DriverMissingStrong
open CoreLink (Files Snapshot)
open DriverGnuDomain.MissingPair.Direct (references)
open DriverTwicePair (Rows Walk)

variable {i : Between} {c : LinkRoutes.Calls i.types}
  {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
  {fs : Files} {xs : List String}

/-- Only the permissive pass is observed. No strict binding or even
successful selection by Bald is required. -/
def Pass (o : Options) (inputs : List Input) (q : Choosing) : Prop :=
  let req := {SystemLink.request o with multiple := true}
  if o.lazy then Lazy.pass req ((supplied o inputs).flatMap Lazy.flatten) = .ok q
  else SystemLink.Request.choose req (supplied o inputs) = .ok q

/-- The input and binding observations needed on reaching diagnosis.
Exclude public TLS resolver references, which need a write-time proof. -/
structure Observed (c : LinkRoutes.Calls i.types) (x : LinkRoutes.Program i.types)
    (p : Selection) (d : Table) (us : List ObjectFile) : Prop where
  static : p.options.static = true
  mask : NoGC c x p
  rows : RowsAgree p d
  slots : ∀ f, f < p.link.source.files.size → ∃ u, us[f]? = some u ∧
    u.sections = p.link.source.files[f]!.sections
  ordinary : ∀ a ∈ p.atoms, Original p a
  early : ∀ a ∈ p.atoms, ∀ r ∈ a.data.relocs, Early p (p.link.key a.file r.symbol)

/-- Command-local specifications. In lazy mode the diagnostic projection
requires ordinary strong references without lost weak COMDAT copies.
The bind observation compares the *selected* shards with the permissive
pass and uses the strict LinkBinding.Mir walk in either mode. -/
structure Checks (c : LinkRoutes.Calls i.types) (inv : Invocation) (fs : Files) (xs : List String)
    (rows : LinkRoutes.Program i.types → Table)
    (objects : LinkRoutes.Program i.types → List ObjectFile) : Prop where
  observe : ∀ p, AsksSystemFor inv fs xs p → ∀ x, LinkRoutes.Stage.inputs c fs xs = some x →
    Observed c x p (rows x) (objects x)
  diagnose : ∀ x, LinkRoutes.Stage.inputs c fs xs = some x →
    c.undefined x.settings x.files x.binding x.live = some () →
    (classified (rows x)).errors (references (objects x) x.live) = []
  bind : ∀ j, HandsFor inv fs xs j → ∀ src o inputs,
    (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) → Covers o = true → o.multiple = false →
    (∀ x ∈ (supplied o inputs).flatMap Lazy.flatten, ∀ l b, x ≠ .shared l b) ∧
    ∀ q, Pass o inputs q → ∃ (project : i.Shards → Rows) (observe : i.Winners → String → Walk),
      DriverTwiceBind.Corresponds c fs xs q project observe

variable {inv : Invocation} {rows : LinkRoutes.Program i.types → Table}
    {objects : LinkRoutes.Program i.types → List ObjectFile}

/-- The actual stage call, without replacing any function of c. -/
theorem missing (h : Checks c inv fs xs rows objects) {p a r}
    (ask : AsksSystemFor inv fs xs p) (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true) :
    (driven c).link fs xs = none := by
  cases sel : LinkRoutes.Stage.inputs c fs xs with
  | none => rw [driven_link]; exact LinkRoutes.link_none_inputs sel
  | some x =>
    have view := h.observe p ask x sel
    have orig := view.ordinary a mem
    obtain ⟨_,slot,same⟩ := view.slots a.file (Live.candidate_place orig.candidate).1
    obtain ⟨_,_,_,hit⟩ := live_error sel view.mask orig mem rel lack
      (view.early a mem r rel) view.rows slot same
    apply linkNone sel
    cases ok : c.undefined x.settings x.files x.binding x.live with
    | none => rfl
    | some u => rw [h.diagnose x sel ok] at hit; cases hit

theorem clash (h : Checks c inv fs xs rows objects) (bad : ClashesFor inv fs xs) :
    (driven c).link fs xs = none := by
  cases bad with
  | missing ask atom rel _ lacks => exact missing h ask atom rel lacks
  | twice hands opened covers gnu strict chosen twice =>
    obtain ⟨_,_,corr⟩ := (h.bind _ hands _ _ _ opened covers strict).2 _
      (by unfold Pass; simp only [gnu,Bool.false_eq_true,ite_false]; exact chosen)
    exact DriverTwiceBind.refused twice corr
  | lazyTwice hands opened covers lazyMode strict twice =>
    obtain ⟨plain,bind⟩ := h.bind _ hands _ _ _ opened covers strict
    obtain ⟨q,chosen,dup⟩ := first_pass plain twice
    obtain ⟨_,_,corr⟩ := bind q (by unfold Pass; simp only [lazyMode,ite_true]; exact chosen)
    exact DriverTwiceBind.refused dup corr

/-- Exactly Correct.refuses, with the original on and invocation. -/
theorem refuses (checks : ∀ fs xs, m.on fs xs → Checks c m.invocation fs xs rows objects) :
    Refuses (driven c) m :=
  fun fs xs here => clash (checks fs xs here)

/-- No assumption about foreign exits on a clashing invocation. -/
theorem driver_refuses (checks : ∀ fs xs, m.on fs xs → Checks c m.invocation fs xs rows objects)
    (faith : ∀ fs xs, m.on fs xs → MeantFor m.invocation fs xs → LinkRoutes.Faithful c fs xs)
    {mix bald} (threads : LinkRoutes.Threads mix) (runs : DrivesFor c m.invocation mix m.on bald)
    (here : m.on fs xs) (bad : ClashesFor m.invocation fs xs) : bald fs xs = none := by
  cases h : bald fs xs with
  | none => rfl
  | some b =>
    have linked := drives_some faith threads runs here (.inr bad) h
    rw [refuses checks fs xs here bad] at linked
    cases linked

#print axioms missing
#print axioms clash
#print axioms refuses
#print axioms driver_refuses
end LinkReference.Equivalence.DriverRefusal

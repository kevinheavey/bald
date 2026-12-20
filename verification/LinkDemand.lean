import LinkDemandMir
import LinkReaders
import LinkCoverage

/-! Final planning attempt for ordinary non-TLS x86-64 definitions.
Rust can retry after either check, so use the final publication records
and the movable set of the last successful round. -/
namespace LinkDemand
open LinkClosure LinkPlan LinkResolve LinkReaders

structure Definition where
  key : Nat
  pin : LinkPrefilter.Mir.Pin
  alias : Option LinkPrefilter.Mir.Pin
  goes : Bool
  placed : Nat
  size : Nat

def Definition.entry (r : Definition) :=
  LinkPrefilter.Mir.publish (some r.pin) r.alias r.goes false r.placed

def retired (defs : List Definition) :=
  defs.flatMap fun r => LinkPrefilter.Mir.record r.key r.entry

structure Attempt where
  defs : List Definition
  previous : Nat → Option Nat
  flag : Bool

def pendingSizes (p : Attempt) (seen : List Nat) :=
  Mir.pending Definition.key Definition.size p.previous p.defs seen

def settled (p : Attempt) (seen : List Nat) :=
  LinkPrefilter.Mir.request (retired p.defs) seen = none ∧
    (p.flag = true → pendingSizes p seen = [])

variable {p : Attempt} {seen : List Nat} {r : Definition}

/-- Local consequence of passing both checks. Address and size are
independent observations even at a forwarded entry. -/
theorem stable (done : settled p seen) (row : r ∈ p.defs) (skip : r.key ∉ seen) :
    r.entry.1 = r.pin.address ∧ (p.flag → p.previous r.key = some r.size) := by
  constructor
  · by_cases goes : r.goes = true
    · apply False.elim
      apply skip
      apply (LinkPrefilter.settled _ _).mp done.1
      exact List.mem_flatMap.mpr ⟨r,row,by
        simp [Definition.entry,LinkPrefilter.pinned,goes,LinkPrefilter.Mir.record]⟩
    · simp [Definition.entry,LinkPrefilter.pinned,goes]
  · intro flag
    apply Classical.byContradiction
    intro diff
    have hit : r.key ∈ pendingSizes p seen := by
      refine List.mem_map.mpr ⟨r,List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨row,by simpa using skip⟩,?_⟩,rfl⟩
      cases old : p.previous r.key <;> simp [old,Mir.resized] at diff ⊢
      exact diff
    simp [done.2 flag] at hit

/-- An object outside the initially edited set retains its contribution
and placement. Reader discovery need not consult old output bytes. -/
structure FixedInputs (e : Edit) (o : LinkAdoption.Objects) : Prop where
  blocks : ∀ b ∈ kept e.next (oracle e.next.input), ∀ a ∈ b.sites,
    owner a ∈ o.whole ∨ (b ∈ kept e.prior (oracle e.prior.input) ∧
      atId e.before a.owner = atId e.after a.owner)

/-- Bind planning records to the independently resolved before and after
layouts. Unchanged definitions may be outside the plan. A promotion has
no obligation to retain its old pin. -/
def Described (p : Attempt) (promotions : List Nat) (k : Nat) (old now : Option Nat) :=
  k ∈ promotions ∨ old = now ∨
    ∃ r ∈ p.defs, r.key = k ∧ old = some r.pin.address ∧ now = some r.entry.1

/-- A selected SIZE use observes the published byte count. The old
lookup can miss, in which case the final check must revisit the name. -/
def SizeDescribed (p : Attempt) (promotions : List Nat) (k : Nat) (old now : Option Nat) :=
  k ∈ promotions ∨ old = now ∨
    ∃ r ∈ p.defs, r.key = k ∧ p.flag = true ∧
      (∀ n, p.previous k = some n → old = some n) ∧ now = some r.size

def Represents (e : Edit) (p : Attempt) (promotions : List Nat) (kind : LinkLayout.Kind) (k : Nat) :=
  (k ∈ e.force → k ∈ promotions) ∧
  if kind.isSize then SizeDescribed p promotions k
    ((oracle e.prior.input k).map Defn.size) ((oracle e.next.input k).map Defn.size)
  else Described p promotions k (address e.prior e.before k) (address e.next e.after k)

open LinkAdoption
variable {e : Edit} {d : Index} {c : Env} {o : Objects} {rs : List Round} {t : LinkAdoption.State}

structure Accepted (d : Index) (c : Env) (o : Objects) (rs : List Round)
    (p : Attempt) (t : LinkAdoption.State) : Prop where
  coherent : Coherent d
  ran : run (service c d o) (initial o) rs = some t
  done : settled p t.names

theorem unseen (accepted : Accepted d c o rs p t) {i k : Nat}
    (use : Uses d i k) (skip : i ∉ t.whole) :
    k ∉ t.names ∧ k ∉ t.promotions := by
  have no := fun h => skip (readers accepted.coherent accepted.ran use h)
  exact ⟨no,fun h => no (promoted accepted.ran (by simp [initial]) k h)⟩

theorem unchanged {ps : List Nat} {k : Nat} {old now : Option Nat}
    (done : settled p seen) (notSeen : k ∉ seen)
    (noPromo : k ∉ ps) (model : Described p ps k old now) : old = now := by
  rcases model.resolve_left noPromo with same | ⟨r,row,rfl,before,after⟩
  · exact same
  · rw [before,after,(stable done row notSeen).1]

theorem left_site (accepted : Accepted d c o rs p t)
    (fixed : FixedInputs e o) (ix : indexed e d.objects)
    {a : Site} (mem : a ∈ liveSites e.next) (skip : owner a ∉ t.whole) :
    a ∈ liveSites e.prior ∧ atId e.before a.owner = atId e.after a.owner ∧
    ∀ k ∈ a.key.toList, k ∉ t.names ∧ k ∉ t.promotions := by
  obtain ⟨b,keptNow,site⟩ := List.mem_flatMap.mp mem
  obtain ⟨old,base⟩ := (fixed.blocks b keptNow a site).resolve_left
    (fun h => skip (grows accepted.ran _ h))
  refine ⟨List.mem_flatMap.mpr ⟨b,old,site⟩,base,?_⟩
  intro k key
  have found := List.all_eq_true.mp (List.all_eq_true.mp ix a mem) k key
  obtain ⟨q,m,h⟩ := List.any_eq_true.mp found
  apply unseen accepted _ skip
  exact ⟨q,m,by simpa using (Bool.and_eq_true _ _).mp h |>.1,
    by simpa using (Bool.and_eq_true _ _).mp h |>.2⟩

theorem coverage (accepted : Accepted d c o rs p t)
    (fixed : FixedInputs e o) (ix : indexed e d.objects)
    (model : ∀ a ∈ liveSites e.next, ∀ k ∈ a.key.toList, Represents e p t.promotions a.kind k) :
    coversFields e t.whole := by
  apply List.all_eq_true.mpr
  intro a mem
  apply decide_eq_true
  by_cases skip : owner a ∈ t.whole
  · exact Or.inl skip
  right
  obtain ⟨old,base,unseenKey⟩ := left_site accepted fixed ix mem skip
  have still : ∀ k ∈ a.key.toList, k ∉ e.force ∧
      (oracle e.prior.input k).map (targetFor e.before a.kind) =
        (oracle e.next.input k).map (targetFor e.after a.kind) := by
    intro k key
    obtain ⟨notSeen,noPromo⟩ := unseenKey k key
    obtain ⟨forced,desc⟩ := model a mem k key
    refine ⟨fun h => noPromo (forced h),?_⟩
    cases test : a.kind.isSize <;> simp only [targetFor,test,Bool.false_eq_true,
      ite_false,ite_true] at desc ⊢
    · exact unchanged accepted.done notSeen noPromo desc
    · rcases desc.resolve_left noPromo with same | ⟨r,row,rfl,flag,before,after⟩
      · exact same
      · exact (before _ ((stable accepted.done row notSeen).2 flag)).trans after.symm
  refine ⟨old,?_,fun k key => (still k key).1⟩
  unfold place
  rw [base]
  cases key : a.key with
  | none => rfl
  | some k =>
    have same := (still k (by simp [key])).2
    simp only [Option.bind,same]

end LinkDemand

namespace LinkDemand
open LinkClosure LinkPlan LinkLayout LinkReaders Relr.Store

/-- Apply the endpoint theorem to an actual final set, without adding the
independent oracle's list of expected users to that set. Includes a
forwarding transition when the corresponding forced names were promoted. -/
theorem endpoint {e : Edit} {d : Index} {old now : Image}
    {c o rs p t} (accepted : Accepted d c o rs p t)
    (fixed : FixedInputs e o) (ix : indexed e d.objects)
    (model : ∀ a ∈ liveSites e.next, ∀ k ∈ a.key.toList, Represents e p t.promotions a.kind k)
    (prior : Prior e old) (current : Valid now) :
    let selected := writes (skipFields e t.whole) now.fields
    LinkRepair.repairs old now.size now.fields =
      some ⟨now.size,now.fields,queue old.bytes selected⟩ ∧
    ∀ f ∈ now.fields, read (queue old.bytes selected) f.file f.width =
      read now.bytes f.file f.width :=
  covered_repair prior current (coverage accepted fixed ix model)

end LinkDemand

import DriverStages
import ImagePlaces

/-! First layout of an ordinary fixed x86-64 executable. The interface to
bald-layout-settle and bald-got-reach is a rule for Calls.next on *all*
address results. It must still be justified for the Rust implementation.
The slow paths and later rounds can use arbitrary hint representations. -/
namespace DriverLastHint
open LinkRoutes SystemLink.Stages
open LinkReference.Equivalence (Between driven Meanings Chose Ready)

/-- Observations after assignment. The places cover all allocated sections,
including empty markers and any unwind header. Rows are the optional recount
and the reservation in the current layout. -/
structure Report where
  image : LayoutImage
  dynamicInfo : Bool
  generatedPltUnwind : Bool
  rows : Option Nat
  reserved : Nat
  relax : Bool
  noRelaxableAddresses : Bool
  wideSymbols : Bool

/-- SMALL_ADDRESS_LIMIT, also x86 reach less MARGIN. -/
def limit : Nat := 2^31 - 16 * 2^20

def small (r : Report) : Bool :=
  r.image.places.all fun p => p.addr + p.size < limit

/-- Fixed static, without a script or target-specific replanning. No
dynamic info means no RELR, authenticated RELR or residue-dependent plan.
Small addresses suffice for the narrow header. The GOT shortcut additionally
checks symbol flags unless relaxation or the relevant loads are absent. -/
def fast (q : Setting) (r : Report) : Bool :=
  !q.shared && !q.moves && !r.dynamicInfo && !r.generatedPltUnwind &&
    small r && (!r.relax || r.noRelaxableAddresses || !r.wideSymbols)

/-- On the fast path the only remaining retry is an FDE count change.
A unique table with a deferred recount reports none here. -/
def retry {H : Type} (q : Setting) (r : Report) (resize : Nat → H) (slow : Option H) : Option H :=
  if fast q r then
    match r.rows with
    | some n => if n = r.reserved then none else some (resize n)
    | none => none
  else slow

structure Ordinary (q : Setting) (r : Report) : Prop where
  executable : q.shared = false
  fixed : q.moves = false
  staticInfo : r.dynamicInfo = false
  noGenerated : r.generatedPltUnwind = false
  low : ∀ p ∈ r.image.places, p.addr + p.size < limit
  got : r.relax = true → r.noRelaxableAddresses = false → r.wideSymbols = false
  fits : ∀ n, r.rows = some n → n = r.reserved

variable {q : Setting} {r : Report}

/-- Even the exclusive end fits a signed displacement from any allocated
header. The span also stays below the GOT reach margin. -/
theorem Ordinary.reach (ok : Ordinary q r) {x y : Place}
    (hx : x ∈ r.image.places) (hy : y ∈ r.image.places) :
    x.addr + x.size - y.addr < limit ∧
    ∀ a, x.addr ≤ a → a ≤ x.addr + x.size →
      -(2^31 : Int) ≤ (a : Int) - y.addr ∧ (a : Int) - y.addr < 2^31 := by
  have := ok.low x hx
  have := ok.low y hy
  unfold limit at *
  constructor
  · omega
  · intro a _ _
    omega

theorem Ordinary.stop (ok : Ordinary q r) {H : Type} (resize : Nat → H) (slow : Option H) :
    retry q r resize slow = none := by
  have short : small r = true := by
    simpa only [small,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] using ok.low
  have got : (!r.relax || r.noRelaxableAddresses || !r.wideSymbols) = true := by
    cases h : r.relax <;> cases e : r.noRelaxableAddresses <;> simp [*]
    exact ok.got h e
  have path : fast q r = true := by
    simp [fast,ok.executable,ok.fixed,ok.staticInfo,ok.noGenerated,short,got]
  cases h : r.rows with
  | none => simp [retry,path,h]
  | some n => simp [retry,path,h,ok.fits n h]

variable {i : Between} {c : Calls i.types} {p : Program i.types} {a : i.types.Addresses}

/-- The adapter relates both outcomes of the first pass to the driver.
In particular it specifies the hint issued on an under- or overestimate. -/
structure Policy (c : Calls i.types) (p : Program i.types) where
  setting : Setting
  report : i.types.Addresses → Report
  resize : i.types.Addresses → Nat → i.types.Hints
  slow : i.types.Addresses → Option i.types.Hints
  rule : ∀ b, c.next p.settings p.files p.binding c.first b =
    retry setting (report b) (resize b) (slow b)

variable (policy : Policy c p) (ok : Ordinary policy.setting (policy.report a))
  (assigned : Stage.addresses c p c.first = some a)
include policy ok assigned

theorem first_last : Stage.Last c p c.first ∧ Stage.assign c p = some a := by
  have terminal : Stage.Last c p c.first := by
    refine ⟨.first, fun b hb => ?_⟩
    rw [assigned] at hb
    cases hb
    rw [policy.rule,ok.stop]
  exact ⟨terminal,by rw [Stage.assign,last_eq terminal,assigned]⟩

theorem settled {files args} (selected : Stage.inputs c files args = some p) :
    Ideal.settled c files args c.first = some () := by
  obtain ⟨⟨_,cmd⟩,objs,binding,_⟩ := known selected
  simp [Ideal.settled,cmd,objs,binding,addresses_eq selected,assigned,policy.rule,ok.stop]

/-- The same round supplies both pipeline results. Assignment already
requires successful slot and frame construction. Undefined symbols remain
a separate gate on scan. -/
theorem results :
    ∃ t f, Stage.slots c p c.first = some t ∧ Stage.frames c p c.first = some f ∧
      (driven c).scan p = (c.undefined p.settings p.files p.binding p.live).map (fun _ => t) ∧
      (∀ u, (driven c).place p u = some (c.sections f,a)) ∧
      Stage.scan c p = (c.undefined p.settings p.files p.binding p.live).map (fun _ => c.count t) ∧
      Stage.unwind c p = some (c.sizes f) := by
  have last := last_eq (first_last policy ok assigned).1
  have addr := assigned
  simp only [Stage.addresses,Option.bind_eq_bind,Option.bind_eq_some_iff] at addr
  obtain ⟨f,frames,_⟩ := addr
  have built := frames
  simp only [Stage.frames,Stage.shape,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,⟨_,_,t,slots,_⟩,_⟩ := built
  refine ⟨t,f,slots,frames,?_,?_,?_,?_⟩
  · cases e : c.undefined p.settings p.files p.binding p.live <;> simp [driven,e,last,slots] <;> rfl
  · intro u
    simp [driven,Stage.arrange,Stage.assign,last,frames,assigned]
    rfl
  · cases e : c.undefined p.settings p.files p.binding p.live <;> simp [Stage.scan,e,last,slots]
  · simp [Stage.unwind,last,frames]

theorem ready {m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)}
    {files args sel extra kept} (chosen : Chose m files args sel extra kept p)
    (defined : c.undefined p.settings p.files p.binding p.live = some ())
    (enough : ∀ t, Stage.slots c p c.first = some t →
      (m.slots t).Enough (sel.grown extra) (m.changes p) kept) :
    ∃ t f, Ready (driven c) m files args sel extra kept p t (c.sections f,a) := by
  obtain ⟨t,f,slots,_,scan,place,_⟩ := results policy ok assigned
  exact ⟨t,f,chosen,by rw [scan,defined]; rfl,enough t slots,place t⟩

#print axioms Ordinary.reach
#print axioms Ordinary.stop
#print axioms first_last
#print axioms settled
#print axioms results
#print axioms ready
end DriverLastHint

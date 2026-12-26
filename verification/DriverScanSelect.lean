import DriverNoGrowPairRoute
import DriverSlotTransport

/-! A direct scan for the GNU two-object route. The fixture's binding is
unit, so recover definitions from its selected bytes in their original
order. Stop before layout. This models the scan, not translated Rust. -/
namespace LinkReference.Equivalence.DriverScanSelect
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (a first files program bfd inputs settles read_a)
open SystemExample (b read_b)
open DriverRouteEvidence.Witness (args stages o1 types)
open LinkShared (second)
open DriverNoGrowPair (Run pair marks)
open DriverNoSlotPC (direct covers)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A successful scan records original uses, even though no table is needed. -/
structure Report where
  slots : Slots
  uses : List (Section × Nat × Reloc)

def uses (p : Selection) (k : Section → Bool) :=
  p.atoms.toList.flatMap fun atom =>
    let s := (atom.file,atom.data.index)
    if k s then (Slots.source p atom).relocs.toList.zipIdx.map fun (r,n) =>
      (s,n,r)
    else []

/-- Even a bound ordinary symbol cannot justify a direct reference to
a section that this run discarded. -/
def targets (p : Selection) (k : Section → Bool) : Bool :=
  p.atoms.toList.all fun atom => !k (atom.file,atom.data.index) ||
    (Slots.source p atom).relocs.toList.all fun r =>
      match p.plan.place (p.link.key atom.file r.symbol) with
      | .inside f i _ => k (f,i)
      | _ => false

def check (p : Selection) (k : Section → Bool) : Option Report :=
  if covers p k && targets p k then some ⟨{},uses p k⟩ else none

theorem served {p : Selection} {k : Section → Bool} {t : Report}
    (ok : check p k = some t) (changes : Section → Nat → Bool) :
    t.slots.Enough p changes k := by
  unfold check at ok
  split at ok
  · rename_i passed
    have rows := (Bool.and_eq_true_iff.mp passed).1
    have enough := DriverNoSlotPC.enough t.slots rows
    simp only [covers,Bool.and_eq_true,List.all_eq_true] at rows
    intro atom mem live n lt
    have all := rows.2 atom (Array.mem_toList_iff.mpr mem)
    simp only [live,Bool.not_true,Bool.false_or,List.all_eq_true] at all
    have row := all n (List.mem_range.mpr lt)
    simp only [direct,Bool.and_eq_true,beq_iff_eq] at row
    exact DriverSlotTransport.transport row.1.1 (enough atom mem live n lt) changes
  · contradiction

noncomputable def recover (os : List ByteArray) : Option Selection := do
  let [u,v] := os | none
  let left ← (ObjectFile.read "a.o" u).toOption
  let right ← (ObjectFile.read "b.o" v).toOption
  let ins : List Input := [.object left,.object right]
  let resolved ← (settleNames o1 ins).toOption
  (Chosen.choose o1 ins (System.named ins resolved.1.link)).toOption

theorem recovered : recover [first,second] = some program := by
  simp only [recover,read_a,read_b,Except.toOption,Option.bind_eq_bind,Option.bind_some,
    show [Input.object a,.object b] = inputs from rfl,settles,DriverNoGrowPair.choice]

noncomputable def scan (x : Run) : Option Report := do
  let p ← recover x.files
  check p (marks x p.link.source.files)

noncomputable def pipeline : Pipeline Run Report (types.Sections × types.Addresses) where
  select := (driven stages).select
  scan := scan
  place _ _ := none
  write _ _ _ := none
  finish _ _ _ := none

noncomputable def model (changes : Run → Section → Nat → Bool) : Meanings Run Report (types.Sections × types.Addresses) where
  invocation := DriverNoGrowPair.model.invocation
  on := DriverNoGrowPair.model.on
  knows x p k := DriverNoGrowPair.model.knows x p k ∧
    ∀ s, k s = true ↔ s ∈ p.sections
  slots := Report.slots
  changes := changes
  places := fun _ => DriverNoGrowPair.model.places ()

variable (changes : Run → Section → Nat → Bool)

/-- Identify the actual grown selection and mask, including for witnesses
other than the one returned by SelectClaim.sound. -/
theorem replay {x : Run} {p : Selection} {k : Section → Bool}
    (known : DriverNoGrowPair.model.knows x p k) :
    p = program ∧ scan x = check p k := by
  obtain ⟨order,_,_,chosen,objects,rfl⟩ := known
  have eq := Except.ok.inj (chosen.symm.trans DriverNoGrowPair.choice)
  refine ⟨eq,?_⟩
  unfold scan
  rw [order,recovered]
  change check program (marks x program.link.source.files) = _
  rw [← eq,objects]

/-- Carry the route's allocated marks into the scan relation. This is
derived from select, not a premise about successful scans. -/
theorem liftChoice {fs argv p extra k x}
    (c : Chose DriverNoGrowPair.model fs argv p extra k x)
    (ok : pipeline.select fs argv = some x) :
    Chose (model changes) fs argv p extra k x := by
  refine ⟨c.linked,c.allowed,c.knows,?_⟩
  obtain ⟨rfl,rfl⟩ := c.linked.1
  rw [(replay c.knows).1,c.knows.2.2.2.2.2]
  exact DriverNoGrowPair.exact_marks ok

theorem selectClaim : SelectClaim pipeline (model changes) := by
  constructor
  · intro fs argv p x linked ok
    obtain ⟨extra,k,c⟩ := DriverNoGrowPair.claim.sound fs argv p x linked ok
    exact ⟨extra,k,liftChoice changes c ok⟩
  · exact DriverNoGrowPair.claim.complete

def field : Report := ⟨{},[((0,1),0,⟨3,2,2,-4,none,none⟩)]⟩

theorem scanned : check program (marks pair #[a,b]) = some field := by kernel_rfl

theorem result {x : Run} {p : Selection} {k : Section → Bool}
    (known : (model changes).knows x p k) : scan x = some field := by
  obtain ⟨eq,run⟩ := replay known.1
  have mask : k = marks pair #[a,b] := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [known.2 s,eq,DriverNoGrowPair.exact_marks DriverNoGrowPair.run]
  rw [run,eq,mask,scanned]

theorem claim : ScanClaim pipeline (model changes) := by
  constructor
  · intro fs argv p extra k x t chose ok
    change scan x = some t at ok
    rw [(replay chose.knows.1).2] at ok
    exact served ok (changes x)
  · intro fs argv p extra k x chose
    left
    change (scan x).isSome = true
    rw [result changes chose.knows]
    rfl

theorem witness :
    ¬ Excused program ∧ pipeline.select files args = some pair ∧
    Chose (model changes) files args program [] (marks pair #[a,b]) pair ∧
    pipeline.scan pair = some field ∧
    field.slots.Enough (program.grown []) (changes pair) (marks pair #[a,b]) := by
  have c := DriverNoGrowPair.chose
  have chosen : Chose (model changes) files args program [] (marks pair #[a,b]) pair :=
    liftChoice changes c DriverNoGrowPair.run
  have ok := result changes chosen.knows
  exact ⟨bfd.2.2,DriverNoGrowPair.run,chosen,ok,(claim changes).sound _ _ _ _ _ _ _ chosen ok⟩

def dropped : Run := {pair with live := fun f _ => f == 0}

theorem rejects :
    marks dropped #[a,b] (0,1) = true ∧ marks dropped #[a,b] (1,1) = false ∧
    covers program (marks dropped #[a,b]) = true ∧ scan dropped = none := by
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  unfold scan
  rw [show dropped.files = [first,second] from rfl,recovered]
  kernel_rfl

#print axioms selectClaim
#print axioms claim
#print axioms witness
#print axioms rejects
end LinkReference.Equivalence.DriverScanSelect

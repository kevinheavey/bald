import DriverClashJoin
import DriverNumberedOriginsBatch

/-! Feed the very same slices to the two zip projections. Build the
worker with the translated Names operations, the serial prefix base
and the empty global cells at that index. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverIndexedClash
open DriverClashJoin DriverProductionDuplicate DriverNumberedOrigins
open bald_resolve_walk (Inputs ShardNotes)
open bald_resolve_walk.bald_resolve_types (Global)
open DriverBindRegions (Row Trace)

variable {ω τ ρ : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]

abbrev Cell (ω : Type) [bald_resolve_walk.Foreign ω] := Option (Global (σ := ω))
abbrev Item (ω : Type) [bald_resolve_walk.Foreign ω] :=
  Drain.Item Row (List (Cell ω)) (List Std.U32)

structure Frame (ω τ ρ : Type) [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
    [bald_resolve_shard_state.Foreign ρ] where
  state : bald_resolve_walk.Walk ω
  sections : Slice Std.U32
  notes : ShardNotes
  receiver : Receiver τ
  names : Names ω τ
  rest : bald_resolve_shard_state.ShardOut (σ := ρ)

variable (ns : Slice Row) (t : Trace (Cell ω))

def numbers : alloc.vec.Vec Row := .from ns.val ns.property
def globals := t.calls.map (·.globals)
def sections := t.calls.map (·.sections)
def items := Drain.work (numbers ns) (globals t) (sections t)

def base (s : Nat) := LinkReference.Keys.narrow (LinkReference.Keys.before ns.val s)

structure Setup (ω τ ρ : Type) [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
    [bald_resolve_shard_state.Foreign ρ] where
  inputs : Inputs (σ := ω)
  storage : bald_resolve_walk.region.Names (σ := ω)
  exclude : Bool
  frame : Item ω → Frame ω τ ρ

variable (p : Setup ω τ ρ)

def Setup.whereAt (s : Nat) := region p.storage s p.exclude (base ns s)

def Setup.worker (q : Item ω) : Worker ω τ ρ where
  T := bald_resolve_walk.Walk ω
  inst := bald_resolve_walk.table p.storage (DriverBindNumbering.index q.1) (base ns q.1) false p.exclude
  t := (p.frame q).state
  sections := (p.frame q).sections
  notes := (p.frame q).notes
  start := (p.frame q).receiver
  names := (p.frame q).names
  frame := (p.frame q).rest

/-- Storage and reporter borrows of the worker. Contents, table laws
and the initial empty lookup will be derived. -/
structure Prepared (q : Item ω) : Prop where
  cells : (p.frame q).state.cells.val = q.2.1.2
  space : (p.frame q).sections.val = q.2.2
  clean : ∀ c ∈ q.2.1.2, c = none
  fits : FirstWrites.Fits (p.frame q).state.cells (p.frame q).state.ready
  matched : DriverClashesBridge.Production.view (p.frame q).receiver.inputs =
    DriverClashesBridge.Walk.view (strict p.inputs)
  shard : (p.frame q).receiver.shard.val = q.1
  fresh : (p.frame q).receiver.errors.val = []
  regular : Regular (strict p.inputs) (p.whereAt ns q.1).walk

structure Serial (a : Collection ρ) (s : Nat) : Prop where
  ran : bald_par.each (fun q => ((p.worker ns q).job (strict p.inputs)).call) (items ns t).val =
    ok a.v.val
  slices : ∀ q ∈ (items ns t).val, (p.frame q).state.cells.val = q.2.1.2 ∧
    (p.frame q).sections.val = q.2.2
  selected : ∀ q, (items ns t).val[s]? = some q → Prepared ns p q

variable {ns t p} {s : Nat} {a : Collection ρ} {row : Row} {walk : DriverBindRegions.Walk (Cell ω)}

theorem position (hn : ns.val[s]? = some row) (hw : t.calls[s]? = some walk) :
    (items ns t).val[s]? = some (s,((row,walk.globals),walk.sections)) := by
  apply Drain.work_index
  · simpa only [numbers,alloc.vec.Vec.from_val] using hn
  · simp [globals,hw]
  · simp [sections,hw]

noncomputable def site (run : Serial ns t p a s) (few : p.inputs.files.val.length ≤ 2^32)
    (hn : ns.val[s]? = some row) (hw : t.calls[s]? = some walk) : Site ω τ a :=
  let q : Item ω := (s,((row,walk.globals),walk.sections))
  let ready := run.selected q (position hn hw)
  { inputs := strict p.inputs
    N := Row
    G := List (Cell ω)
    S := List Std.U32
    numbers := numbers ns
    regions := globals t
    sections := sections t
    workers := p.worker ns
    collected := Or.inl run.ran
    q := q
    numbered := by simpa only [q,numbers,alloc.vec.Vec.from_val] using hn
    region := by simp [q,globals,hw]
    section_ := by simp [q,sections,hw]
    matched := ready.matched
    fresh := ready.fresh
    on := (p.whereAt ns s).walk
    shows := fun u k => (u.cells.val[k]?).join
    Inv := fun u cur _ => FirstWrites.Fits u.cells u.ready ∧
      ∀ f, cur = some f → bald_resolve_walk.hereOf p.storage f = some u.here
    Does := fun _ _ _ => True
    laws := bald_resolve_walk.table_lawful p.storage (DriverBindNumbering.index s) (base ns s) false p.exclude
    steady := fun _ _ _ _ _ _ _ _ _ _ => trivial
    regular := ready.regular
    few := few
    strict := rfl
    inv := ⟨ready.fits,fun _ h => by cases h⟩
    initial := by
      intro n
      change ((p.frame q).state.cells.val[n]?).join = none
      rw [ready.cells]
      cases e : q.2.1.2[n]? with
      | none => rfl
      | some c => rw [ready.clean c (List.mem_of_getElem? e)]; rfl }

/-- Even the opaque map and every auxiliary field at this index
survive the two error-vector updates. -/
theorem sameFrame (v : Site ω τ a) {y : bald_resolve_shard_state.ShardOut (σ := ρ)}
    (hit : a.rows[v.q.1]? = some y) :
    y = { v.worker.frame with errors := y.errors } := by
  obtain ⟨_,_,row⟩ := Drain.collected_at v.collected
    (Drain.work_index v.numbered v.region v.section_)
  unfold Collection.rows Drain.shard_out at hit
  obtain ⟨before,es,at_,_,rfl⟩ := List.getElem?_zipWith_eq_some.mp hit
  cases Option.some.inj (at_.symm.trans row)
  rfl

#print axioms sameFrame
#print axioms position
#print axioms site
end LinkReference.Equivalence.DriverIndexedClash

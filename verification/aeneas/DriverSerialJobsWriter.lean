import DriverSerialJobs

/-! A selector for the existing serial writer. It computes the spans from
the same output offsets used for job addresses. Only a supported batch
replaces the previous selector. The proofs below exclude that fallback. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionDeferred DriverSerialCaller BaldStage
open LinkRoutes (Stores)
namespace DriverSerialJobs
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def offsets (place : Std.U32 → Std.U64) : core.ops.function.Fn Unit Std.U32 Std.U64 where
  FnMutInst := {
    FnOnceInst := { call_once := fun _ s => ok (place s) }
    call_mut := fun _ s => ok (place s,()) }
  call := fun _ s => ok (place s)

variable {σ L : Type} [Foreign σ] [hooks : Rust.Hooks σ]

structure Request (σ L : Type) [Foreign σ] [h : Rust.Hooks σ] where
  ctx : Context σ L
  chunks : Chunks
  n : Std.Usize
  par : h.Par
  notes : Stores
  outside : accepts ctx chunks = true →
    ∀ x ∈ inputs chunks, External par (prepare ctx x)

namespace Request
variable (r : Request σ L)

def schedule := bald_output_build.schedule (offsets r.ctx.offset) () r.n r.chunks

def parts (spans : alloc.vec.Vec bald_output_build.Span) :=
  (ordered r.chunks spans).map (prepare r.ctx)

theorem included {spans : alloc.vec.Vec bald_output_build.Span} {x : Copy}
    (mem : x ∈ ordered r.chunks spans) : x ∈ inputs r.chunks := by
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
  exact (List.mem_filter.mp hit).1

def batch (spans : alloc.vec.Vec bald_output_build.Span)
    (yes : accepts r.ctx r.chunks = true) : Batch σ L where
  par := r.par
  jobs := r.parts spans
  notes := r.notes
  whole := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact whole yes (r.included hx) (r.outside yes x (r.included hx))

def choose (old : Batch σ L) : Batch σ L :=
  if yes : accepts r.ctx r.chunks = true then
    match r.schedule.match with
    | .ok (_,spans,_) => r.batch spans yes
    | _ => old
  else old

structure Valid : Prop where
  small : r.n.val ≤ 2^32
  tables : ∀ c ∈ r.chunks, ∀ f ∈ c, bald_output_build.Valid r.n.val f
  room : (r.chunks.flatten.map bald_output_build.copies).flatten.length ≤ Std.U32.max
  allowed : accepts r.ctx r.chunks = true

theorem selected (valid : r.Valid) :
    ∃ files spans total, r.schedule = ok (files,spans,total) ∧
      Scheduled r.chunks files spans total ∧
      ∀ old, r.choose old = r.batch spans valid.allowed := by
  obtain ⟨files,spans,total,ran,order⟩ := scheduled (offsets r.ctx.offset) () r.ctx.offset
    (fun _ => rfl) r.n valid.small r.chunks valid.tables valid.room
  refine ⟨files,spans,total,ran,order,fun old => ?_⟩
  simp only [choose,dite_eq_left valid.allowed,schedule,ran,Result.match.ok]

variable [ForeignCalls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- Each plan is indexed by its source file and section. No assumption
about the order of plans or the outcome of any earlier job. -/
def plans (fields : Nat → Nat → Fields) (spans : alloc.vec.Vec bald_output_build.Span) :=
  (ordered r.chunks spans).map fun x => fields x.file x.input.index.val

theorem ready {us : List (Parsed τ)} {fields : Nat → Nat → Fields}
    (localPlan : ∀ x ∈ inputs r.chunks,
      Ready us (prepare r.ctx x) (fields x.file x.input.index.val))
    (spans : alloc.vec.Vec bald_output_build.Span) :
    List.Forall₂ (Ready us) (r.parts spans) (r.plans fields spans) := by
  have each := fun x (hx : x ∈ ordered r.chunks spans) => localPlan x (r.included hx)
  unfold parts plans
  generalize ordered r.chunks spans = copies at each ⊢
  induction copies with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp each
    exact .cons head (ih rest)

end Request

variable {τ : Type} [bald_output_apply_types.Foreign τ]

abbrev Source (σ L τ : Type) [Foreign σ] [Rust.Hooks σ] [bald_output_apply_types.Foreign τ] :=
  Settings → List (Parsed τ) → Binding τ → Sections → Addresses → Option (Request σ L)

def select (source : Source σ L τ) (old : Select σ L τ) : Select σ L τ :=
  fun x us b s v =>
    let previous := old x us b s v
    match source x us b s v with
    | none => previous
    | some r => r.choose previous

variable [ForeignCalls σ] {inner : Inner}

/-- The jobs returned by the writer, their translated Rust walk and the
installed contents answer all use the very spans returned by schedule. -/
theorem written (speaks : Apply.Speaks σ) (c : LinkRoutes.Calls (inner.types τ))
    (source : Source σ L τ) (old : Select σ L τ)
    (x : Settings) (us : List (Parsed τ)) (b : Binding τ) (s : Sections) (v : Addresses)
    (fields : Nat → Nat → Fields)
    {r : Request σ L} (hit : source x us b s v = some r) (valid : r.Valid)
    (localPlan : ∀ q ∈ inputs r.chunks,
      Ready us (prepare r.ctx q) (fields q.file q.input.index.val)) :
    let chosen := select source old
    ∃ files spans total, r.schedule = ok (files,spans,total) ∧
      Scheduled r.chunks files spans total ∧
      (writer c chosen).jobs x us b s v = some (r.parts spans) ∧
      walk r.par r.notes [] (r.parts spans) =
        ok (reference r.notes [] (r.parts spans) (r.plans fields spans)) ∧
      (install c chosen).contents x us b s v =
        reference r.notes [] (r.parts spans) (r.plans fields spans) := by
  intro chosen
  obtain ⟨files,spans,total,run,order,pick⟩ := r.selected valid
  have eq : chosen x us b s v = r.batch spans valid.allowed := by
    unfold chosen select
    rw [hit]
    exact pick _
  have jobs : (writer c chosen).jobs x us b s v = some (r.parts spans) := by
    simp only [writer,eq,Request.batch]
  have computedPlan := computed speaks r.notes [] (r.ready localPlan spans)
  refine ⟨files,spans,total,run,order,jobs,?_,?_⟩
  · exact (serialRust r.notes [] _ (r.batch spans valid.allowed).whole).trans computedPlan
  · apply (writer c chosen).agrees _ _ _ _ _ _ _ jobs
    simp only [writer,eq,Request.batch,DriverSerialCaller.ordered]
    exact computedPlan

#print axioms Request.selected
#print axioms Request.ready
#print axioms written
end DriverSerialJobs

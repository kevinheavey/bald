import DriverSerialCallerPlan
import DriverSerialCallerRust

/-! Two uses at the contents call. The positive path uses the layout
fields to calculate the answer. On the negative path a range error in
an earlier job takes precedence over the deferred resolver. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage DriverProductionDeferred
open LinkRoutes (Content Stores)
namespace DriverSerialCaller
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {σ L τ : Type} [Foreign σ] [ForeignCalls σ] [bald_output_apply_types.Foreign τ]
  [Rust.Hooks σ] {inner : Inner} {c : LinkRoutes.Calls (inner.types τ)} {prog : Program τ}
  {o : Sections} {addr : Addresses} {choose : Select σ L τ}

/-- No agreement premise on the contents call. The installed caller
returns exactly the stores computed by the independent plan. -/
theorem planned (speaks : Apply.Speaks σ) {x : Settings} {us : List (Parsed τ)}
    {b : Binding τ} {plans : List Fields}
    (ready : List.Forall₂ (Ready us) (choose x us b o addr).jobs plans) :
    (install c choose).contents x us b o addr =
      reference (choose x us b o addr).notes [] (choose x us b o addr).jobs plans := by
  refine (writer c choose).agrees _ _ _ _ _ _ _ rfl ?_
  simp only [writer,ordered]
  exact computed speaks _ [] ready

/-- The caller succeeds exactly when all planned fields fit. In
particular no store can turn a range-valid plan into a refusal. -/
theorem accepted (speaks : Apply.Speaks σ) {x : Settings} {us : List (Parsed τ)}
    {b : Binding τ} {plans : List Fields}
    (ready : List.Forall₂ (Ready us) (choose x us b o addr).jobs plans) :
    ((install c choose).contents x us b o addr).isSome =
      (List.zipWith fits (choose x us b o addr).jobs plans).all id := by
  have status {ps : List (Part σ L)} {fss : List Fields}
      (h : List.Forall₂ (Ready us) ps fss) (notes acc : Stores) :
      (reference notes acc ps fss).isSome = (List.zipWith fits ps fss).all id := by
    induction h generalizing acc with
    | nil => rfl
    | cons head _ ih =>
      rcases decideSection speaks head with ⟨fit,_,_,_,put⟩ | ⟨fit,_⟩
      · simp [reference,fit,put,Except.toOption,ih]
      · simp [reference,fit]
  rw [planned speaks ready]
  exact status ready _ _

omit [Rust.Hooks σ] in
/-- A prefix either really returned all its shares or already refused,
regardless of the next job, suffix or finish callback. -/
theorem prior (speaks : Apply.Speaks σ) {us : List (Parsed τ)}
    {ps : List (Part σ L)} {plans : List Fields} (ready : List.Forall₂ (Ready us) ps plans) :
    (∀ q ∈ ps, Returned q) ∨
    ∀ rest finish, serial finish (ps ++ rest) = ok none := by
  induction ready with
  | nil => exact .inl (by simp)
  | @cons p fs ps plans h _ ih =>
    rcases decideSection speaks h with ⟨_,l,u,ran,_⟩ | ⟨_,e,l,u,ran⟩
    · rcases ih with success | failed
      · exact .inl (List.forall_mem_cons.mpr ⟨⟨false,l,u,ran⟩,success⟩)
      · right
        intro rest finish
        simp only [List.cons_append,serial,propagate,ran,bind_ok]
        exact failed rest _
    · right
      intro rest finish
      simp [serial,propagate,ran]

variable {p : Part σ L} {a : Assignment} {n : Std.U32} {pos : Std.Usize}
  {id : Slots.bald_input_types.GlobalId} {g : Slots.bald_resolve_types.Global}

/-- The same production site as DriverProductionDeferred.contents,
without a Writer or a Returned hypothesis. Later jobs need no row proofs. -/
theorem deferred (speaks : Apply.Speaks σ) {before after : List (Part σ L)}
    {plans : List Fields}
    (jobs : (choose prog.settings prog.files prog.binding o addr).jobs =
      before ++ p :: after)
    (ready : List.Forall₂ (Ready prog.files) before plans)
    {obj : Parsed τ} {x : SharedTypes.bald_elf_abi.Rela}
    (site : Site prog p a n pos obj x) (m : Mapped a n id g) (h : Input p a n (copyRow x)) :
    (install c choose).contents prog.settings prog.files prog.binding o addr = none ∧
    ∀ old, LinkRoutes.Stage.apply (install c choose) prog.inner o addr old = none := by
  have selected : (writer c choose).jobs prog.settings prog.files prog.binding o addr =
      some (before ++ p :: after) := congrArg some jobs
  rcases prior speaks ready with success | failed
  · exact contents (writer c choose) selected success site m h
  · have stopped := (writer c choose).agrees _ _ _ _ _ _ _ selected (failed (p :: after) _)
    exact ⟨stopped,fun old => by simp [LinkRoutes.Stage.apply,Program.inner,stopped]⟩

#print axioms planned
#print axioms accepted
#print axioms prior
#print axioms deferred
end DriverSerialCaller

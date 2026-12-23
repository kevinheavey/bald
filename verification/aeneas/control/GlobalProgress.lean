import ControlProgress
import GlobalProof

/-! The Rust discriminants choose among the eight definitions.
Other observations include the result of each fallible call. Even a
failing path ends in a concrete write of the Rust Result. -/
open Aeneas.Control Observe Observe.Contract Control_bald_layout_assign_values
namespace GlobalEffects
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

inductive Kind where
  | section | common | linker | absolute | weak | deferred | dynamic | discarded
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .section => "bald_resolve_types::Definition::Section"
  | .common => "bald_resolve_types::Definition::Common"
  | .linker => "bald_resolve_types::Definition::LinkerDefined"
  | .absolute => "bald_resolve_types::Definition::Absolute"
  | .weak => "bald_resolve_types::Definition::WeakUndef"
  | .deferred => "bald_resolve_types::Definition::DeferredUndef"
  | .dynamic => "bald_resolve_types::Definition::Dynamic"
  | .discarded => "bald_resolve_types::Definition::DiscardedCommon"

inductive Prompt where
  | definition
  | ppc64
  | branch (yes no : String)

def question : Test → Prompt
  | .value "copy _173" => .branch "6u8" "*"
  | .value _ => .branch "true" "false"
  | .variant "(*_4).2" => .definition
  | .variant "(_563.0 as variant core::option::Option::Some)._0" =>
    .branch "bald_resolve_types::StrongReference::File" "*"
  | .variant "(*_421).metadata.arch" | .variant "(*(*_1).prep).1" => .ppc64
  | .variant name =>
    if ["_42","_53","_101","_140","_176","_623","_93","_113"].contains name then
      .branch "core::ops::control_flow::ControlFlow::Continue" "core::ops::control_flow::ControlFlow::Break"
    else .branch "core::option::Option::Some" "*"

def Prompt.labels : Prompt → List String
  | .definition => [Kind.section,.common,.linker,.absolute,.weak,.deferred,.dynamic,.discarded].map Kind.name
  | .ppc64 => ["bald_elf_types::Arch::Ppc64","bald_elf_types::Arch::Ppc64Be","*"]
  | .branch y n => [y,n]

structure Tests where
  kind : Kind
  answer : Test → Bool
  bigEndian : Bool := false

def Tests.ask (q : Tests) (t : Test) : String :=
  match question t with
  | .definition => q.kind.name
  | .ppc64 => if q.answer t then
      if q.bigEndian then "bald_elf_types::Arch::Ppc64Be" else "bald_elf_types::Arch::Ppc64"
    else "*"
  | .branch y n => if q.answer t then y else n

theorem includes (q : Tests) (t : Test) : q.ask t ∈ (question t).labels := by
  unfold Tests.ask
  cases question t with
  | definition => simp only [Prompt.labels]; cases q.kind <;> decide
  | ppc64 => cases q.answer t <;> cases q.bigEndian <;> simp [Prompt.labels]
  | branch => cases q.answer t <;> simp [Prompt.labels]

def accepts : Exit → Bool
  | .ret | .jump _ => true
  | .switch t arms (some _) => arms.map Prod.fst ++ ["*"] == (question t).labels
  | .switch t arms none => arms.map Prod.fst == (question t).labels
  | .abort => false

private theorem found {k : String} {arms : List (String × Nat)}
    (h : k ∈ arms.map Prod.fst) : ∃ j, arms.lookup k = some j := by
  induction arms with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨v,n⟩ := pair
    by_cases eq : k = v
    · exact ⟨n,by simp [List.lookup,eq]⟩
    · have ne : (k == v) = false := by simp [eq]
      simpa [List.lookup,ne] using ih (by simpa [eq] using h)

theorem admits (q : Tests) (exit : Exit) (ok : accepts exit) :
    exit = .ret ∨ ∃ j, successor q.ask exit = some j := by
  cases exit with
  | ret => exact .inl rfl
  | abort => contradiction
  | jump j => exact .inr ⟨j,rfl⟩
  | switch t arms other =>
    right
    cases other with
    | none =>
      obtain ⟨j,h⟩ := found (arms := arms) (k := q.ask t) (by
        rw [eq_of_beq (show (arms.map Prod.fst == (question t).labels) = true from ok)]
        exact includes q t)
      exact ⟨j,by simp [successor,h]⟩
    | some d => simp only [successor]; cases arms.lookup (q.ask t) <;> exact ⟨_,rfl⟩

theorem forward : (List.range 618).all (progress blocks data_fn_general accepts) = true := by
  decide +kernel

theorem exists_trace (q : Tests) : ∃ xs, Trace compiled q.ask 0 xs := by
  unfold compiled
  rw [← whole]
  apply terminates events _ (admits q)
  · decide +kernel
  · intro pc bound
    rw [count] at bound
    exact List.all_eq_true.mp forward pc (List.mem_range.mpr bound)

theorem equivalent (q : Tests) (xs : List Event) :
    Trace compiled q.ask 0 xs ↔ Trace graph q.ask 0 xs := by
  refine ⟨reduced,fun h => ?_⟩
  obtain ⟨ys,run⟩ := exists_trace q
  rw [h.unique (reduced run)]
  exact run

theorem run {q : Tests} {xs : List Event} {fuel : Nat}
    (h : execute graph q.ask fuel 0 = some xs) : Trace compiled q.ask 0 xs :=
  (equivalent q xs).mpr (traced h)

#print axioms equivalent
#print axioms run

end GlobalEffects

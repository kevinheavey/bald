import CliNormalize

/-! Reconstruct the exact spelling and remaining cursor before a
handler runs. Reading a word to classify -undefined makes that same
word available to the handler. -/
open Aeneas Aeneas.Std Result CliSpelling CliText
open bald_args_pe_gnu bald_args_spelling core.iter.traits.iterator
open CliDriver CliDriver.Parser
namespace CliNormalize

attribute [local implicit_reducible] Str
variable {I : Type}

def ordinary (i : I) (lld : Bool) (src : Str) (v : Option Str) (j : I) : Str × ArgumentCursor I :=
  if src = toStr "-undefined" ∧ lld = false then
    match v with
    | none => (src, ⟨j,none,lld⟩)
    | some w =>
      (if w ∈ treatments then toStr "--undefined-treatment" else toStr "--undefined", ⟨j,some w,lld⟩)
  else joined ⟨i,none,lld⟩ src

variable (it : Iterator I Str)

theorem fresh (i : I) (lld : Bool) (src : Str) {v : Option Str} {j : I}
    (read : it.next i = ok (v,j)) :
    ArgumentCursor.split it ⟨i,none,lld⟩ src = ok (ordinary i lld src v j) := by
  unfold ordinary
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    cases v <;> exact CliSpelling.undefined it i j _ read
  · rename_i h
    exact normal it _ _ (or_iff_not_imp_left.mpr (fun eq => by
      by_contra! no
      exact h ⟨not_not.mp eq, by simpa using no⟩))

def expected (i : I) (lld : Bool) (g : Grammar) (arg src : Str) (retry short : Bool)
    (v : Option Str) (j : I) : Str × ArgumentCursor I :=
  let c := ArgumentCursor.mk i none lld
  match strategy g arg retry short with
  | .unchanged => (arg,c)
  | .symbol => (toStr "--undefined",c)
  | .ordinary => ordinary i lld src v j
  | .retry => expanded c arg src

theorem splitInput (d : ParserDriver) (i : I) (lld : Bool) (arg src : Str) (retry short : Bool)
    {v : Option Str} {j : I} (read : it.next i = ok (v,j)) :
    ParserDriver.split_argument it d ⟨i,none,lld⟩ arg src retry short =
      ok (expected i lld (model d).1 arg src retry short v j) := by
  rw [choose]
  simp only [expected]
  cases strategy (model d).1 arg retry short with
  | unchanged | symbol => rfl
  | ordinary => exact fresh it _ _ _ read
  | retry => exact fromOriginal it _ _ _

variable {σ : Type} [CliWidths.Tables σ]

theorem decision (d : ParserDriver) (i : I) (lld : Bool) (arg src : Str) (retry short : Bool)
    {v : Option Str} {j : I} (read : it.next i = ok (v,j)) :
    let (head,next) := expected i lld (model d).1 arg src retry short v j
    ParserDriver.prepare_argument it d ⟨i,none,lld⟩ arg src retry short =
      ok ((head,replacement (model d).1 head short),next) := by
  unfold ParserDriver.prepare_argument
  rw [splitInput it d i lld arg src retry short read, bind_ok]
  cases expected i lld (model d).1 arg src retry short v j
  simp [canonical]

theorem shortJoined (d : ParserDriver) (c : ArgumentCursor I) (arg src : Str) (retry : Bool)
    (regular : arg ≠ toStr "-undefined") : ParserDriver.prepare_argument it d c arg src retry true = ok ((arg,none),c) := by
  simp [ParserDriver.prepare_argument, choose, strategy, regular, canonical, replacement]

end CliNormalize

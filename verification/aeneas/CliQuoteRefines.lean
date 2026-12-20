import CliQuote
import CliQuoting
import CliInitial
import CliCommonRefines

/-! Use the Rust control parser on each visible group, then pass the
last request to the Rust choice of response tokenizer. -/
open Aeneas Aeneas.Std Result CliGroups CliNumeric
open bald_args_spelling.scan (ResponseQuoting)
open bald_response (Quoting)
namespace CliQuote.Extracted

set_option maxHeartbeats 1800000
attribute [local implicit_reducible] Str

def instruction (coff : Bool) (w : String) : Option ResponseQuoting :=
  if w = "--rsp-quoting=posix" then some (.Joined false)
  else if w = "--rsp-quoting=windows" then some (.Joined true)
  else if coff then none
  else if w = "-rsp-quoting=posix" then some (.Joined false)
  else if w = "-rsp-quoting=windows" then some (.Joined true)
  else if w = "--rsp-quoting" then some .Separate
  else if w = "-rsp-quoting" then some .Separate
  else none

private theorem distribute {p : Prop} [Decidable p] (a b : Option ResponseQuoting) :
    ok (if p then a else b) = if p then ok a else ok b := by split <;> rfl

theorem parse (coff : Bool) (w : String) (valid : w.toByteArray.size ≤ Std.U32.max) :
    ResponseQuoting.parse (toStr w valid) coff = ok (instruction coff w) := by
  simp only [ResponseQuoting.parse, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    identical, instruction, distribute]

theorem covered (coff : Bool) (w : String) (valid : w.toByteArray.size ≤ Std.U32.max)
    (which : ResponseQuoting) (hit : ResponseQuoting.parse (toStr w valid) coff = ok (some which)) :
    candidate w := by
  rw [parse] at hit
  unfold instruction at hit
  split_ifs at hit <;> simp_all [candidate]

def wordOK (word : String → Str) (s : String) := ∃ h, word s = toStr s h

def applyHead (coff : Bool) (word : String → Str) (previous : Option Bool) (g : Group) : Result (Option Bool) := do
  let tag ← ResponseQuoting.parse (word g.head) coff
  match tag with
  | none => ok previous
  | some mode => mode.update previous (g.values.head?.map word)

private theorem separate (word : String → Str) (prev : Option Bool) (value : Option String)
    (valid : ∀ v ∈ value, wordOK word v) :
    ResponseQuoting.Separate.update prev (value.map word) = ok ((fromValue value).or prev) := by
  cases value with
  | none => rfl
  | some x =>
    obtain ⟨h, eq⟩ := valid x rfl
    simp only [eq, Option.map_some, ResponseQuoting.update, core.str.traits.PartialEqStr.eq,
      bind_ok, decide_eq_true_eq, identical, fromValue]
    split_ifs <;> rfl

theorem update (coff : Bool) (word : String → Str) (prev : Option Bool) (g : Group)
    (valid : ∀ w ∈ g.head :: g.values, wordOK word w) :
    applyHead coff word prev g = ok ((request coff g).or prev) := by
  obtain ⟨h, eq⟩ := valid g.head (by simp)
  have next := separate word prev g.values.head?
    (fun v mem => valid v (List.mem_cons_of_mem _ (List.mem_of_mem_head? mem)))
  simp only [applyHead, eq, parse, bind_ok, instruction, request]
  split_ifs <;> first | rfl | exact next | simp_all

/-- Only the separate quoting forms require a lookahead. -/
def owns (coff : Bool) (width : Arity) :=
  ∀ w next, coff = false → (w = "--rsp-quoting" ∨ w = "-rsp-quoting") → 0 < width w next

open bald_args_spelling.scan CliCommon.Extracted in
/-- The shared startup table gives either separate spelling one
operand, irrespective of numeric mode or of the prospective value. -/
theorem separate_width (w : String) (sep : w = "--rsp-quoting" ∨ w = "-rsp-quoting")
    (h : w.toByteArray.size ≤ Std.U32.max) (numeric : Bool) (next : Option Str) :
    (do
      let tag ← CommonOperand.parse (toStr w h) numeric
      match tag with
      | some t => t.count next
      | none => ok 0#usize) = ok 1#usize := by
  rw [classify]
  have hit : lookup (toStr w h) (catalogue numeric) = some .Required := by
    rcases sep with rfl | rfl <;> simp [lookup, catalogue, identical]
  rw [hit, bind_ok]
  rfl

private theorem lookahead (coff : Bool) (width : Arity) (bounds : owns coff width)
    (w : String) (xs : List String) :
    request coff ⟨w, xs⟩ = request coff ⟨w, xs.take (width w xs.head?)⟩ := by
  by_cases c : coff
  · simp [request, c]
  by_cases sep : w = "--rsp-quoting" ∨ w = "-rsp-quoting"
  · have nonzero := bounds w xs.head? (Bool.eq_false_iff.mpr c) sep
    have equal : (xs.take (width w xs.head?)).head? = xs.head? := by
      cases h : width w xs.head? with
      | zero => omega
      | succ n => cases xs <;> rfl
    simp [request, equal]
  · simp [request, sep]

/-- Fold the Rust decisions over raw heads. As in response_options, look
at the next word first, then skip the current head's operand count. -/
def run (coff : Bool) (word : String → Str) (width : Arity) : Option Bool → List String → Result (Option Bool)
  | prev, [] => ok prev
  | prev, w :: xs =>
    if w = "--" then ok prev
    else do
      let mode ← applyHead coff word prev ⟨w, xs⟩
      run coff word width mode (xs.drop (width w xs.head?))
termination_by _ xs => xs.length
decreasing_by simp

theorem history (coff : Bool) (word : String → Str) (width : Arity) (bounds : owns coff width)
    (prev : Option Bool) (ws : List String) (valid : ∀ w ∈ ws, wordOK word w) :
    run coff word width prev ws = ok ((setting coff width ws).or prev) := by
  cases hw : ws with
  | nil => rw [run]; simp [setting, latest, split]
  | cons w xs =>
    rw [hw] at valid
    by_cases last : w = "--"
    · simp [last, run, setting, latest, split]
    rw [run, ite_eq_right last, update coff word prev ⟨w, xs⟩ valid, bind_ok,
      lookahead coff width bounds, history coff word width bounds _ (xs.drop (width w xs.head?))
        (fun _ mem => valid _ (List.mem_cons_of_mem w (List.mem_of_mem_drop mem))),
      step coff width w xs last]
    dsimp only
    cases setting coff width (xs.drop (width w xs.head?)) <;> rfl
termination_by ws.length
decreasing_by simp [hw]

def syntaxOf : SyntaxMode → Quoting
  | .posix => .Posix
  | .windows => .Windows
  | .undecided => .Undecided

theorem mode (hostWindows msvc explicit gnu : Bool) (asked : Option Bool) :
    Quoting.initial hostWindows msvc explicit gnu asked =
      ok ((initial hostWindows msvc explicit gnu asked).map syntaxOf id) := by
  cases asked with
  | none =>
    cases hostWindows <;> cases msvc <;> cases explicit <;> cases gnu <;>
      simp [Quoting.initial, initial, syntaxOf, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Quoting.Insts.CoreCmpPartialEqQuoting.eq, Discriminant.read_discriminant, Quoting.read_discriminant]
  | some b =>
    cases hostWindows <;> cases msvc <;> cases gnu <;> cases b <;>
      simp [Quoting.initial, initial, syntaxOf, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Quoting.Insts.CoreCmpPartialEqQuoting.eq, Discriminant.read_discriminant, Quoting.read_discriminant]

/-- The preliminary test uses the more permissive grammar even when
the real driver might turn out to be COFF. It includes every candidate. -/
theorem detect (w : String) (h : w.toByteArray.size ≤ Std.U32.max) :
    (do
      let tag ← ResponseQuoting.parse (toStr w h) false
      ok tag.isSome) = ok (candidate w) := by
  rw [parse, bind_ok]
  unfold instruction
  split_ifs <;> simp_all [candidate]

/-- Last valid request in the *whole* argument list, even though the
control scan reads a bounded prefix with saturating length arithmetic.
The caller supplies an upper bound on the last candidate and the driver. -/
theorem startup (coff : Bool) (word : String → Str) (width : Arity) (bounds : owns coff width)
    (hostWindows msvc explicit gnu : Bool) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) (valid : ∀ w ∈ ws, wordOK word w)
    (k : Nat) (no : ∀ w ∈ ws.drop k, candidate w = false) :
    (do
      let asked ← run coff word width none (ws.take (min Std.Usize.max (k+1)))
      Quoting.initial hostWindows msvc explicit gnu asked) =
      ok ((initial hostWindows msvc explicit gnu (setting coff width ws)).map syntaxOf id) := by
  have saturate : ws.take (min Std.Usize.max (k+1)) = ws.take (k+1) := by
    rw [Nat.min_comm, ← List.take_take, List.take_of_length_le fits]
  rw [saturate, history coff word width bounds none _ (fun _ mem => valid _ (List.mem_of_mem_take mem)),
    bind_ok, through coff width ws k no]
  cases setting coff width ws <;> exact mode _ _ _ _ _

/-- Include the early return when the reverse search finds no control.
Additional non-quoting controls may occur anywhere. -/
theorem bounded (coff : Bool) (word : String → Str) (width : Arity) (bounds : owns coff width)
    (hostWindows msvc explicit gnu : Bool) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) (valid : ∀ w ∈ ws, wordOK word w)
    (extra : String → Bool) :
    (do
      let k := limit extra ws
      let asked ← if k = 0 then ok none else run coff word width none (ws.take (min Std.Usize.max (k+1)))
      Quoting.initial hostWindows msvc explicit gnu asked) =
      ok ((initial hostWindows msvc explicit gnu (setting coff width ws)).map syntaxOf id) := by
  have no := suffix extra ws
  dsimp only
  split
  · rename_i miss
    rw [miss, List.drop_zero] at no
    rw [bind_ok, quiet coff width ws no]
    exact mode _ _ _ _ _
  · exact startup coff word width bounds hostWindows msvc explicit gnu ws fits valid _ no

end CliQuote.Extracted

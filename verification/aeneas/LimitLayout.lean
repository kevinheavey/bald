import LimitRules

/-! Independent layout requirements in unbounded bytes and pages.
The only arithmetic on machine words in this specification reads the
inputs. In particular an entire 64-bit address space has a size in ℕ. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def pageSize : PageSize → Nat
  | .Byte => 1
  | .Standard => 65536

def cliPages : PageSize → Bool → Nat
  | .Byte,false => 2^32 - 1
  | .Standard,false => 65536
  | .Byte,true => 2^34
  | .Standard,true => 2^18

def formatPages : PageSize → Bool → Nat
  | .Byte,false => 2^32 - 1
  | .Standard,false => 65536
  | .Byte,true => 2^64 - 1
  | .Standard,true => 2^48

abbrev span (x : LimitErrors) := pageSize x.config.page
abbrev top (x : LimitErrors) := cliPages x.config.page x.memory64
abbrev budget (x : LimitErrors) := top x * span x
abbrev capacity (x : LimitErrors) := formatPages x.config.page x.memory64

def initialPages (x : LimitErrors) : Nat :=
  match x.config.initial with
  | none => required x ⌈/⌉ span x
  | some n => (bytes n).val / span x

def fixed : Maximum → Bool
  | .Fixed => true
  | _ => false

def maxPages (x : LimitErrors) : Option Nat :=
  match x.config.maximum with
  | .Bytes n => some ((bytes n).val / span x)
  | .Fixed | .Automatic =>
    if (fixed x.config.maximum ∧ initialPages x ≠ 0) ∨ (x.shared ∧ ¬x.pic) then some (initialPages x)
    else if x.shared then some (top x)
    else none

structure Fits (x : LimitErrors) : Prop where
  aligned : size x % span x = 0
  space : size x = 0 ∨ required x ≤ budget x
  requested : ∀ n, x.config.initial = some n →
    (bytes n).val % span x = 0 ∧ required x ≤ (bytes n).val ∧ (bytes n).val ≤ budget x
  encodable : initialPages x ≤ capacity x
  maximum : ∀ n, x.config.maximum = .Bytes n →
    (bytes n).val % span x = 0 ∧ (bytes n).val ≤ budget x
  grows : ∀ n, maxPages x = some n → initialPages x ≤ n

theorem scale (x : LimitErrors) : unit x = span x := by
  unfold unit policy span
  cases x.config.page <;> cases x.memory64 <;> rfl

theorem nonzero (x : LimitErrors) : 0 < span x := by
  unfold span
  cases x.config.page <;> decide

theorem growthCap (x : LimitErrors) : (policy x).max_pages.val = top x := by
  unfold policy top
  cases x.config.page <;> cases x.memory64 <;> rfl

theorem pageCap (x : LimitErrors) : limit x = capacity x := by
  unfold limit policy capacity
  cases x.config.page <;> cases x.memory64 <;> rfl

theorem byteCap (x : LimitErrors) :
    budget x = min (cli x) (capacity x * span x) := by
  unfold budget top span cli policy capacity
  cases x.config.page <;> cases x.memory64 <;> decide

theorem cliSmall (x : LimitErrors) : cli x < 2^64 := lt _

#print axioms scale
#print axioms growthCap
#print axioms pageCap
#print axioms byteCap
end Wasm.Limits

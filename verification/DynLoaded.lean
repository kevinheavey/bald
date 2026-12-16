import DynGroup

/-! Compare two publications even when their slot arrays and providers
moved. Only the two reference bases need to be supplied. -/
namespace Relr.Dynamic

open Elf

def Expr.target (e : Expr) (dw : Bool) (symbols : List Symbol) (bias : Nat) : Option Nat :=
  match e with
  | .relr a | .relative a => some ((bias+a) % 2^64)
  | .absolute s a => (resolveWith dw symbols s).map fun v => (v+a) % 2^64
  | .glob s | .jump s => (resolveWith dw symbols s).map fun v => v % 2^64

theorem target_exact {e : Expr} {dw : Bool} {symbols : List Symbol} {bias word : Nat}
    (h : Value symbols bias e word dw) : e.target dw symbols bias = some word := by
  cases e <;> simp only [Value,Expr.target] at h ⊢
  · rw [h]
  · rw [h]
  all_goals
    obtain ⟨v,ok,rfl⟩ := h
    rw [(resolveWith_iff _ _ _ _).mpr ok]
    rfl

def offset64 (x base : Nat) := (x + 2^64 - base % 2^64) % 2^64

abbrev Observation := Nat × Option NameBytes × Option NameBytes × Option Nat

def observation (r : Request) (slots provider : Nat) (value : Option Nat) : Observation :=
  (offset64 r.site slots,r.expr.ref.map Symbol.name,r.expr.ref.bind Symbol.versionName,
    value.map (offset64 · provider))

def inOrder (o : Dso) := o.rs.mergeSort fun x y => decide (x.site ≤ y.site)

variable {a b : Source} {asrc bsrc : List Source} {dw ew : Bool}

def Program.observed (p : Program a asrc dw) (o : Dso) (slots provider : Nat) :=
  (inOrder o).map fun r => observation r slots provider (some (peek 8 (p.loaded o) r.site))

def Program.predicted (p : Program a asrc dw) (o : Dso) (slots provider : Nat) :=
  (inOrder o).map fun r => observation r slots provider
    (r.expr.target dw (scopeOf p.objects) o.src.bias)

theorem Program.trace_sound (p : Program a asrc dw) {o : Dso} (ho : o ∈ p.objects)
    (slots provider : Nat) : p.observed o slots provider = p.predicted o slots provider := by
  apply List.map_congr_left
  intro r h
  have perm : (inOrder o).Perm o.rs := List.mergeSort_perm _ _
  have v := (p.loaded_sound ho).1 r (perm.mem_iff.mp h)
  exact congrArg (observation r slots provider) (target_exact v).symm

/-- Comparing all live words and their symbolic requests at corresponding
offsets gives exactly the result of comparing the two resolved plans. -/
theorem versioned_rebind (p : Program a asrc dw) (q : Program b bsrc ew)
    {o u : Dso} (ho : o ∈ p.objects) (hu : u ∈ q.objects)
    (slots provider slots' provider' : Nat) :
    p.observed o slots provider = q.observed u slots' provider' ↔
    p.predicted o slots provider = q.predicted u slots' provider' := by
  rw [p.trace_sound ho,q.trace_sound hu]

end Relr.Dynamic

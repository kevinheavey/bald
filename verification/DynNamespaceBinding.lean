import DynLazyGroup

/-! One resident object under a changing lookup scope. Eager references
see the initial scope. Each PLT miss sees the scope at that demand. A
successful lookup retains a provider even when LD_BIND_NOT inhibits the
write. A cache hit performs no new lookup. -/
namespace Relr.Dynamic.Namespace
open Elf Store

abbrev Names := List NameBytes

structure Binding where
  slots : Lazy.State
  pins : Names

structure Call where
  scope : List Symbol
  site : Nat
  sym : Symbol

def Call.row (u : Call) : Request := ⟨u.site,.jump u.sym⟩

def provider (p : Lazy.Policy) (scope : List Symbol) (s : Symbol) : Option NameBytes :=
  if s.bindLocal || s.visibility != 0 then none
  else (search p.dynamicWeak scope s).map Symbol.owner

def initialPins (p : Lazy.Policy) (scope : List Symbol) (o : Dso) :=
  ((Lazy.initialRows p o).filterMap fun r => r.expr.ref.bind (provider p scope)).eraseDups

def launch (p : Lazy.Policy) (scope : List Symbol) (o : Dso) : Binding :=
  ⟨Lazy.start p scope o,initialPins p scope o⟩

def Call.lookup (u : Call) (p : Lazy.Policy) :=
  resolveWith p.dynamicWeak u.scope u.sym

def Call.install (u : Call) (p : Lazy.Policy) (bindNot : Bool) (b : Binding) (v : Nat) : Binding :=
  ⟨if bindNot then b.slots else Lazy.patch b.slots u.site v,
    ((provider p u.scope u.sym).toList ++ b.pins).eraseDups⟩

def dispatch (p : Lazy.Policy) (bindNot : Bool) (b : Binding) (u : Call) : Option Nat × Binding :=
  if b.slots.pending u.site then
    match u.lookup p with
    | none => (none,b)
    | some v => (some (v%2^64),u.install p bindNot b v)
  else (some (peek 8 b.slots.mem u.site),b)

inductive Trace (p : Lazy.Policy) (bindNot : Bool) (o : Dso) (scope : List Symbol) :
    List Call → Binding → Prop
  | start (ok : Lazy.ready p scope o) : Trace p bindNot o scope [] (launch p scope o)
  | step {us b} (prev : Trace p bindNot o scope us b) (u : Call) (hr : u.row ∈ o.rs) :
      Trace p bindNot o scope (us ++ [u]) (dispatch p bindNot b u).2

variable {p : Lazy.Policy} {bindNot : Bool} {o : Dso} {scope : List Symbol}
    {us : List Call} {b : Binding} {u : Call} {s : Symbol} {a v : Nat} {n : NameBytes}

theorem chosen :
    provider p scope s = some n ↔ s.bindLocal = false ∧ s.visibility = 0 ∧
    ∃ t, SelectedWith p.dynamicWeak scope s t ∧ t.owner = n := by
  simp only [provider,← selected_iff]
  split
  · rename_i h
    simp [Bool.or_eq_true] at h
    rcases h with h|h <;> simp [h]
  · rename_i h
    simp at h
    simp [h.1,h.2,Option.map_eq_some_iff]

theorem startup :
    n ∈ (launch p scope o).pins ↔ ∃ r ∈ Lazy.initialRows p o,
      ∃ s, r.expr.ref = some s ∧ provider p scope s = some n := by
  simp [launch,initialPins,List.mem_filterMap,Option.bind_eq_some_iff]

theorem hit (cached : b.slots.pending u.site = false) :
    dispatch p bindNot b u = (some (peek 8 b.slots.mem u.site),b) := by
  simp [dispatch,cached]

theorem missing (pending : b.slots.pending u.site) (absent : u.lookup p = none) :
    dispatch p bindNot b u = (none,b) ∧
      ∀ v, ¬ ResolvedWith p.dynamicWeak u.scope u.sym v := by
  exact ⟨by simp [dispatch,pending,absent],by unfold Call.lookup at absent; simp [← resolveWith_iff,absent]⟩

theorem miss (pending : b.slots.pending u.site) (found : u.lookup p = some v) :
    dispatch p bindNot b u = (some (v%2^64),u.install p bindNot b v) ∧
    ResolvedWith p.dynamicWeak u.scope u.sym v ∧
    (bindNot → (dispatch p bindNot b u).2.slots = b.slots) ∧
    (bindNot = false →
      (dispatch p bindNot b u).2.slots.pending u.site = false ∧
      peek 8 (dispatch p bindNot b u).2.slots.mem u.site = v%2^64) := by
  have target := (resolveWith_iff _ _ _ _).mp found
  have word := (Lazy.first_call (policy := p) pending found).2.1
  simp [dispatch,pending,found,target,Call.install]
  cases bindNot <;> simp [Lazy.patch]
  exact word

theorem pins :
    n ∈ (dispatch p bindNot b u).2.pins ↔ n ∈ b.pins ∨
      (b.slots.pending u.site ∧ provider p u.scope u.sym = some n) := by
  unfold dispatch
  split
  · rename_i pending
    split
    · rename_i absent
      have no : provider p u.scope u.sym ≠ some n := by
        intro h
        obtain ⟨a,b,t,win,_⟩ := chosen.mp h
        simp [Call.lookup,resolveWith,a,b,(selected_iff _ _ _ _).mpr win] at absent
      simp [no]
    · simp [Call.install,pending,or_comm]
  · rename_i done
    simp [done]

theorem Trace.ready (h : Trace p bindNot o scope us b) : Lazy.ready p scope o := by
  induction h with
  | start ok => exact ok
  | step _ _ _ ih => exact ih

theorem Trace.eager (h : Trace p bindNot o scope us b) (now : Lazy.eager p o.dir.ts) :
    b = launch p scope o := by
  induction h with
  | start => rfl
  | step _ _ _ ih => simp [ih,dispatch,launch,Lazy.start,now]

end Relr.Dynamic.Namespace

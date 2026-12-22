import Aeneas

/-! A completion order for independent read/modify/write operations.
A worker may observe arbitrary changes at other addresses. Its own
cell must still have the initial contents when it reads it. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Worker
set_option maxHeartbeats 2000000

variable {A K V S : Type} [DecidableEq K]

def run (step : S → A → Result S) : List A → S → Result S
  | [], s => ok s
  | a :: rest, s => do
    let next ← step s a
    run step rest next

structure Effect (get : S → K → V) (s next : S) (k : K) (value : V) : Prop where
  written : get next k = value
  other : ∀ i, i ≠ k → get next i = get s i

def Independent (key : A → K) (get : S → K → V) (step : S → A → Result S)
    (initial : S) (goal : K → V) (work : List A) :=
  ∀ a ∈ work, ∀ s, get s (key a) = get initial (key a) →
    ∃ next, step s a = ok next ∧ Effect get s next (key a) (goal (key a))

variable {key : A → K} {get : S → K → V} {step : S → A → Result S}
    {initial : S} {goal : K → V} {work schedule : List A}

private theorem finish (safe : Independent key get step initial goal work)
    (unique : (work.map key).Nodup) :
    ∃ final, run step work initial = ok final ∧
      ∀ i, get final i = if i ∈ work.map key then goal i else get initial i := by
  induction work generalizing initial with
  | nil => exact ⟨initial,rfl,fun _ => by simp⟩
  | cons a rest ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    obtain ⟨next,call,effect⟩ := safe a (by simp) initial rfl
    have tail : Independent key get step next goal rest := by
      intro b mem s cell
      have ne : key b ≠ key a := by
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨b,mem,eq⟩)
      exact safe b (List.mem_cons_of_mem _ mem) s (cell.trans (effect.other _ ne))
    obtain ⟨final,restCall,contents⟩ := ih tail unique.2
    refine ⟨final,by rw [run,call,bind_ok,restCall],?_⟩
    intro i
    simp only [contents,List.map_cons,List.mem_cons]
    by_cases eq : i = key a
    · subst i
      simp [effect.written]
    · simp [eq,effect.other i eq]

theorem Independent.execute (safe : Independent key get step initial goal work)
    (unique : (work.map key).Nodup) (order : schedule.Perm work) :
    ∃ final, run step schedule initial = ok final ∧
      ∀ i, get final i = if i ∈ work.map key then goal i else get initial i := by
  have moved := order.map key
  have next : Independent key get step initial goal schedule :=
    fun a h => safe a (order.mem_iff.mp h)
  obtain ⟨final,call,read⟩ := finish next (moved.nodup_iff.mpr unique)
  exact ⟨final,call,fun i => by simp only [read,moved.mem_iff]⟩

end LinkReference.Worker

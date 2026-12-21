import LinkComdatRows

/-! Keep the first group of each signature, in extraction order.
Apply the translated marking loop once for every later group, then
read the resulting per-file masks when selecting declarations. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
namespace LinkReference.Comdat
set_option maxHeartbeats 2000000

def collect (r : Request) : List Nat → List Group → Masks → Result Masks
  | _, [], t => ok t
  | seen, g :: gs, t =>
    if g.signature ∈ seen then do
      let u ← add r t g
      collect r seen gs u
    else collect r (g.signature :: seen) gs t

theorem collected {r : Request} {t : Masks} (sized : Sized r t)
    (seen : List Nat) (gs : List Group) (rows : ∀ g ∈ gs, Valid r g) :
    ∃ u, collect r seen gs t = ok u ∧ Sized r u ∧
      ∀ id, lost u id ↔ lost t id ∨ id ∈ losers seen gs := by
  induction gs generalizing seen t with
  | nil => exact ⟨t,rfl,sized,by simp [losers]⟩
  | cons g gs ih =>
    have tail : ∀ x ∈ gs, Valid r x := fun x h => rows _ (List.mem_cons_of_mem _ h)
    rw [collect,losers]
    by_cases old : g.signature ∈ seen
    · obtain ⟨u,run,next,bits⟩ := added sized (rows _ List.mem_cons_self)
      obtain ⟨v,rest,done,view⟩ := ih next seen tail
      refine ⟨v,by rw [ite_eq_left old,run,bind_ok,rest],done,?_⟩
      intro id
      rw [view,bits,ite_eq_left old,List.mem_append,or_assoc]
    · rw [ite_eq_right old,ite_eq_right old]
      exact ih sized _ tail

def surviving (r : Request) (os : List Object) : Result (List Defn) := do
  let t ← collect r [] (os.flatMap Object.groups) (fun _ => none)
  ok ((os.flatMap Object.defs).filter fun d => !(lost t d.sectionId))

theorem surviving_ok {r : Request} {j : Job} (ready : prepare r = .ok j) (host : Binding.InMemory r) :
    surviving r (select j.source.input) = ok (unmasked j.source.input) := by
  have init : Sized r (fun _ => none) := by simp [Sized]
  obtain ⟨t,run,_,view⟩ := collected init [] _ (fun _ m => valid ready host m)
  have agrees (id : Nat) : lost t id = (discarded j.source.input).contains id := by
    apply Bool.eq_iff_iff.mpr
    rw [view]
    simp [lost,discarded]
  simp only [surviving,run,bind_ok,agrees,unmasked]

end LinkReference.Comdat

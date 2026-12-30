import WasmParseMeets
import Lean.Elab.Tactic

/-! Steps and loops of Bald's readers, whatever their names are. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse

open Lean Elab Tactic Meta in
/-- Unfold the function that a goal `Meets r g good bad run` runs, whatever its name. Aeneas numbers the loops of a function. -/
elab "opened" : tactic => withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless type.isApp do throwError "not about a run: {type}"
  let run ← whnfR type.appArg!
  let some body ← delta? run | throwError "nothing to unfold in {run}"
  replaceMainGoal [← goal.change (.app type.appFn! body.headBeta)]

/-- **A loop that reads `n` things and then, in its last turn, what comes after them.** -/
theorem loop_then {α γ σ ι St ρ : Type} {g : Get α} {k : Array α → Get γ} {step : St → Result (ControlFlow St ρ)} (st : ι → Reader → σ → St)
    (at_ : ι → Nat) (hi : Nat) (Inv : List α → σ → Reader → Prop) {good : ρ → Reader → γ → Prop} {bad : ρ → Prop}
    (turn : ∀ lo found s r, at_ lo < hi → found.length = at_ lo → Inv found s r → Meets r g
      (fun x r' w => ∃ j s', x = ControlFlow.cont (st j r' s') ∧ at_ j = at_ lo + 1 ∧ Inv (found ++ [w]) s' r')
      (fun x => ∃ y, x = ControlFlow.done y ∧ bad y) (step (st lo r s)))
    (last : ∀ lo (ws : Array α) s r, ¬ at_ lo < hi → ws.size = hi → Inv ws.toList s r → Meets r (k ws)
      (fun x r' w => ∃ y, x = ControlFlow.done y ∧ good y r' w) (fun x => ∃ y, x = ControlFlow.done y ∧ bad y) (step (st lo r s))) :
    ∀ n lo (found : Array α) s r, at_ lo + n = hi → found.size = at_ lo → Inv found.toList s r →
      Meets r (g.many n found >>= k) good bad (loop step (st lo r s)) := by
  intro n
  induction n with
  | zero =>
    intro lo found s r left len inv
    rw [loop.eq_def]
    intro w q read
    obtain ⟨_,run,⟨r',a,b,y,rfl,is⟩ | ⟨y,rfl,is⟩⟩ := last lo found s r (by omega) (by omega) inv w q read
    · exact ⟨y,Straight.pass run _,.inl ⟨r',a,b,is⟩⟩
    · exact ⟨y,Straight.pass run _,.inr is⟩
  | succ n ih =>
    intro lo found s r left len inv
    rw [loop.eq_def,many_succ,get_assoc]
    refine Meets.then (turn lo found.toList s r (by omega) (by simpa using len) inv) ?_ ?_
    · rintro _ r' w same ⟨j,s',rfl,jv,inv'⟩
      exact ih j (found.push w) s' r' (by omega) (by simp [len,jv]) (by simpa using inv')
    · rintro _ ⟨y,rfl,b⟩
      exact ⟨y,rfl,b⟩

/-! ### Steps that read nothing -/

/-- `run` returns something that `P` holds for. -/
def Ran {α : Type} (P : α → Prop) (run : Result α) : Prop := ∃ x, run = ok x ∧ P x

theorem Meets.skip {α ρ σ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {P : σ → Prop} {run : Result σ} {K : σ → Result ρ}
    (h : Ran P run) (more : ∀ x, P x → Meets r g good bad (K x)) : Meets r g good bad (run >>= K) := by
  obtain ⟨x,run,p⟩ := h
  exact (more x p).as (Straight.pass run _)

theorem Ran.then {α β : Type} {P : α → Prop} {Q : β → Prop} {run : Result α} {K : α → Result β} (h : Ran P run) (more : ∀ x, P x → Ran Q (K x)) :
    Ran Q (run >>= K) := by
  obtain ⟨x,run,p⟩ := h
  obtain ⟨y,run',q⟩ := more x p
  exact ⟨y,(Straight.pass run _).trans run',q⟩

theorem Ran.step {α β : Type} {Q : β → Prop} {run : Result α} {x : α} {K : α → Result β} (h : run = ok x) (more : Ran Q (K x)) : Ran Q (run >>= K) :=
  Ran.then (P := (· = x)) ⟨x,h,rfl⟩ (by rintro _ rfl; exact more)

/-- `any` returns if the test does, and it is false if the test is false for each. -/
theorem any_ran {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P} {Q : T → Prop} (test : ∀ x, Ran (fun y => y.2 = p ∧ (Q x → y.1 = false)) (pred.call_mut p x))
    (s : Slice T) : Ran (fun x => (∀ y ∈ s.val, Q y) → x.1 = false) (core.slice.iter.IteratorSliceIter.any pred ⟨s,0⟩ p) := by
  choose f run is using test
  refine ⟨_,core.slice.iter.IteratorSliceIter.any_eq pred p (fun x => (f x).1) (fun x => by rw [run x]; exact congrArg (fun q => ok ((f x).1,q)) (is x).1) s 0,
    fun none_ => ?_⟩
  simp only [List.drop_zero,List.any_eq_false]
  intro y mem
  rw [(is y).2 (none_ y mem)]; simp

theorem many_grows {α : Type} {g : Get α} {b : ByteArray} : ∀ {n : Nat} {found ws : Array α} {p q : Nat}, g.many n found b p = .ok (ws,q) →
    ∃ rest, ws.toList = found.toList ++ rest ∧ rest.length = n := by
  intro n
  induction n with
  | zero => intro found ws p q h; cases h; exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    intro found ws p q h
    obtain ⟨x,p',-,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rest,e,len⟩ := ih h
    exact ⟨x::rest,by simpa using e,by simp [len]⟩

/-- **A loop over a counted list whose values `ws` are known.** `Inv k` holds after `k` of them. -/
theorem loop_ran {α σ ι St ρ : Type} {g : Get α} {step : St → Result (ControlFlow St ρ)} (st : ι → Reader → σ → St) (at_ : ι → Nat) (hi : Nat) (ws : Array α)
    (Inv : Nat → σ → Prop) {Q : ρ → Prop}
    (turn : ∀ lo s r w q, at_ lo < hi → Inv (at_ lo) s → ws[at_ lo]? = some w → g (input r) r.pos.val = .ok (w,q) →
      Ran (fun x => (∃ j s' r', x = cont (st j r' s') ∧ at_ j = at_ lo + 1 ∧ Inv (at_ lo + 1) s' ∧ r'.bytes = r.bytes ∧ r'.pos.val = q) ∨ ∃ y, x = done y ∧ Q y) (step (st lo r s)))
    (last : ∀ lo s r, ¬ at_ lo < hi → Inv hi s → Ran (fun x => ∃ y, x = done y ∧ Q y) (step (st lo r s))) :
    ∀ n lo (found : Array α) s r q, at_ lo + n = hi → found.size = at_ lo → Inv (at_ lo) s → g.many n found (input r) r.pos.val = .ok (ws,q) →
      Ran Q (loop step (st lo r s)) := by
  intro n
  induction n with
  | zero =>
    intro lo found s r q left len inv read
    rw [loop.eq_def]
    obtain ⟨_,run,y,rfl,is⟩ := last lo s r (by omega) (by rwa [← left])
    exact ⟨y,Straight.pass run _,is⟩
  | succ n ih =>
    intro lo found s r q left len inv read
    rw [loop.eq_def]
    obtain ⟨w,p,one,rest⟩ := WasmLink.Parse.get_bind.1 read
    have here : ws[at_ lo]? = some w := by
      obtain ⟨more,e,-⟩ := many_grows rest
      rw [← Array.getElem?_toList,e,← len]; simp
    obtain ⟨_,run,⟨j,s',r',rfl,jv,inv',same,place⟩ | ⟨y,rfl,is⟩⟩ := turn lo s r w p (by omega) inv here one
    · obtain ⟨y,run',is⟩ := ih j (found.push w) s' r' q (by omega) (by simp [len,jv]) (jv ▸ inv') (by rw [input,same,place]; exact rest)
      exact ⟨y,(Straight.pass run _).trans run',is⟩
    · exact ⟨y,Straight.pass run _,is⟩

end WasmParse

import WasmParseSymbols

/-! What Bald reads of a file that the Lean linker accepts. `Does` says that Bald reads just what a plain reader does. Here Bald may
refuse more, which is enough for files that both accept. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse

/-- If `g` accepts from `r` on, then `run` returns. Either `good` holds for that, the reader after it and the value of `g`, and both end
at the same place, or Bald has refused, which `bad` says. -/
def Meets {α ρ : Type} (r : Reader) (g : Get α) (good : ρ → Reader → α → Prop) (bad : ρ → Prop) (run : Result ρ) : Prop :=
  ∀ w q, g (input r) r.pos.val = .ok (w,q) → ∃ x, run = ok x ∧ ((∃ r', r'.bytes = r.bytes ∧ r'.pos.val = q ∧ good x r' w) ∨ bad x)

theorem Does.meets {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : Does r g good bad run) : Meets r g good bad run := by
  intro w q read
  obtain ⟨x,run,⟨r',w',same,read',is⟩ | ⟨-,b⟩⟩ := h
  · cases read.symm.trans read'
    exact ⟨x,run,.inl ⟨r',same,rfl,is⟩⟩
  · exact ⟨x,run,.inr b⟩

/-- The same for a second reader that accepts less, or gives something else at the same place. -/
theorem Meets.weaken' {α β ρ : Type} {r : Reader} {g : Get α} {g' : Get β} {good : ρ → Reader → α → Prop} {good' : ρ → Reader → β → Prop}
    {bad : ρ → Prop} {run : Result ρ} (h : Meets r g good bad run)
    (k : ∀ w q, g' (input r) r.pos.val = .ok (w,q) →
      (∃ v, g (input r) r.pos.val = .ok (v,q) ∧ ∀ x r', r'.pos.val = q → good x r' v → good' x r' w)) : Meets r g' good' bad run := by
  intro w q read
  obtain ⟨v,read',more⟩ := k w q read
  obtain ⟨x,run,⟨r',same,at_,is⟩ | b⟩ := h v q read'
  · exact ⟨x,run,.inl ⟨r',same,at_,more x r' at_ is⟩⟩
  · exact ⟨x,run,.inr b⟩

theorem Meets.weaken {α β ρ : Type} {r : Reader} {g : Get α} {g' : Get β} {good : ρ → Reader → α → Prop} {good' : ρ → Reader → β → Prop}
    {bad : ρ → Prop} {run : Result ρ} (h : Meets r g good bad run)
    (k : ∀ w q, g' (input r) r.pos.val = .ok (w,q) → (∃ v, g (input r) r.pos.val = .ok (v,q) ∧ ∀ x r', good x r' v → good' x r' w)) :
    Meets r g' good' bad run :=
  h.weaken' fun w q read => (k w q read).imp fun _ x => ⟨x.1,fun x' r' _ => x.2 x' r'⟩

theorem Meets.as {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run run' : Result ρ}
    (h : Meets r g good bad run) (e : run' = run) : Meets r g good bad run' := e ▸ h

theorem Meets.then {α γ σ ρ : Type} {r : Reader} {g : Get α} {f : α → Get γ} {run : Result σ} {good : σ → Reader → α → Prop} {bad : σ → Prop}
    {good' : ρ → Reader → γ → Prop} {bad' : ρ → Prop} {K : σ → Result ρ} (h : Meets r g good bad run)
    (more : ∀ x r' w, r'.bytes = r.bytes → good x r' w → Meets r' (f w) good' bad' (K x))
    (stop : ∀ x, bad x → ∃ y, K x = ok y ∧ bad' y) : Meets r (g >>= f) good' bad' (Bind.bind run K) := by
  intro w q read
  obtain ⟨v,p,first,rest⟩ := WasmLink.Parse.get_bind.1 read
  obtain ⟨x,run,⟨r',same,at_,is⟩ | b⟩ := h v p first
  · rw [run,Straight.pass rfl K]
    obtain ⟨y,run',⟨r2,same',at',is'⟩ | b⟩ := more x r' v same is w q (by rw [input,same,at_]; exact rest)
    · exact ⟨y,run',.inl ⟨r2,same'.trans same,at',is'⟩⟩
    · exact ⟨y,run',.inr b⟩
  · rw [run,Straight.pass rfl K]
    obtain ⟨y,run',b⟩ := stop x b
    exact ⟨y,run',.inr b⟩

theorem Meets.pure {α ρ : Type} {r : Reader} {w : α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {x : ρ} (h : good x r w) :
    Meets r (Pure.pure w) good bad (ok x) := by
  intro v q read
  cases read
  exact ⟨x,rfl,.inl ⟨r,rfl,rfl,h⟩⟩

theorem Meets.fail {α ρ : Type} {r : Reader} {reason : String} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ} :
    Meets r (Get.fail reason) good bad run := fun _ _ read => absurd read WasmLink.Parse.get_fail

/-- What the Lean linker checks can be used. -/
theorem Meets.check {α ρ : Type} {r : Reader} {test : Bool} {reason : String} {f : Unit → Get α} {good : ρ → Reader → α → Prop}
    {bad : ρ → Prop} {run : Result ρ} (h : test = true → Meets r (f ()) good bad run) : Meets r (Get.check test reason >>= f) good bad run := by
  intro w q read
  obtain ⟨yes,rest⟩ := WasmLink.Parse.get_check.1 read
  exact h yes w q rest

/-- Bald has refused. -/
theorem Meets.stop {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : ∃ x, run = ok x ∧ bad x) : Meets r g good bad run := by
  obtain ⟨x,run,b⟩ := h
  exact fun _ _ _ => ⟨x,run,.inr b⟩

theorem get_assoc {α β γ : Type} (g : Get α) (f : α → Get β) (h : β → Get γ) : ((g >>= f) >>= h) = (g >>= fun x => f x >>= h) := by
  funext b p
  simp only [Bind.bind]
  cases g b p <;> rfl

theorem get_pure_bind {α β : Type} (x : α) (f : α → Get β) : ((Pure.pure x : Get α) >>= f) = f x := rfl

/-- `?` on a method of the reader, and what comes after it. -/
theorem Meets.bind {α β γ ρ : Type} {r : Reader} {g : Get α} {same : β → α → Prop} {run : Result (Answer β × Reader)} {f : α → Get γ}
    {good : ρ → Reader → γ → Prop} {bad : ρ → Prop} {K : Answer β × Reader → Result ρ} (h : Meets r g (Gives same) Fails run)
    (more : ∀ v r' w, r'.bytes = r.bytes → same v w → Meets r' (f w) good bad (K (.Ok v,r')))
    (stop : ∀ e s, ∃ x, K (.Err e,s) = ok x ∧ bad x) : Meets r (g >>= f) good bad (Bind.bind run K) :=
  h.then (by rintro _ r' w same ⟨v,rfl,vw⟩; exact more v r' w same vw) (by rintro _ ⟨e,s,rfl⟩; exact stop e s)

theorem name_meets (r : Reader) : Meets r Codec.name.get (Gives fun v w => named v = w) Fails (bald_wasm_binary.binary.Reader.name_ref r) := by
  intro w q read
  obtain ⟨x,run,⟨r',w',same,read',is⟩ | ⟨-,b⟩⟩ := name_ref_reads r
  · cases (WasmLink.Parse.text_name read').symm.trans read
    exact ⟨x,run,.inl ⟨r',same,rfl,is⟩⟩
  · exact ⟨x,run,.inr b⟩

theorem many_succ {α : Type} (g : Get α) (n : Nat) (found : Array α) : g.many (n+1) found = (g >>= fun x => g.many n (found.push x)) := rfl

/-- **A loop that reads a counted list.** `st` is its state at a number, a reader and what it has built, and `out` what it returns then.
`Inv` says what it has built from the values so far. -/
theorem loop_meets {α σ ι St ρ : Type} {g : Get α} {step : St → Result (ControlFlow St ρ)} (st : ι → Reader → σ → St) (at_ : ι → Nat) (hi : Nat)
    (out : σ → Reader → ρ) (Inv : List α → σ → Reader → Prop) {bad : ρ → Prop}
    (turn : ∀ lo found s r, at_ lo < hi → found.length = at_ lo → Inv found s r → Meets r g
      (fun x r' w => ∃ j s', x = ControlFlow.cont (st j r' s') ∧ at_ j = at_ lo + 1 ∧ Inv (found ++ [w]) s' r')
      (fun x => ∃ y, x = ControlFlow.done y ∧ bad y) (step (st lo r s)))
    (last : ∀ lo s r, ¬ at_ lo < hi → step (st lo r s) = ok (.done (out s r))) :
    ∀ n lo (found : Array α) s r, at_ lo + n = hi → found.size = at_ lo → Inv found.toList s r →
      Meets r (g.many n found) (fun x r' w => ∃ s', x = out s' r' ∧ w.size = hi ∧ Inv w.toList s' r') bad (loop step (st lo r s)) := by
  intro n
  induction n with
  | zero =>
    intro lo found s r left len inv
    rw [loop.eq_def]
    exact (Meets.pure (w := found) ⟨s,rfl,by omega,inv⟩).as (Straight.pass (last lo s r (by omega)) _)
  | succ n ih =>
    intro lo found s r left len inv
    rw [loop.eq_def,many_succ]
    refine Meets.then (turn lo found.toList s r (by omega) (by simpa using len) inv) ?_ ?_
    · rintro _ r' w same ⟨j,s',rfl,jv,inv'⟩
      exact ih j (found.push w) s' r' (by omega) (by simp [len,jv]) (by simpa using inv')
    · rintro _ ⟨y,rfl,b⟩
      exact ⟨y,rfl,b⟩

end WasmParse

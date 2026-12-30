import WasmParseReader

/-! What Bald reads of a file that the Lean linker accepts. `Does` says that Bald reads just what a plain reader does. Here Bald may
refuse more, which is enough for files that both accept. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `ensure!` on a test. -/
theorem not_ok (b : Bool) : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok (!b) := rfl

/-- The error of an `ensure!` whose text has no arguments. -/
theorem told (s : Str) : (do let a ← core.fmt.Arguments.from_str s; anyhow.__private.format_err a) = ok () :=
  (Straight.pass rfl _).trans rfl

theorem literal {kind : Std.U8} {k : Nat} (h : kind.val = k) : kind = ⟨BitVec.ofNat 8 k⟩ := by
  subst h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt kind.bv.isLt).symm)

theorem index_val (v : Std.U32) : (UScalar.cast .Usize v).val = v.val := by
  rw [UScalar.cast_val_eq]
  have := v.hBounds
  rcases Std.Usize.bounds_eq with h | h <;> scalar_tac

/-- What `?` does with an error. -/
theorem passed {β : Type} (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame anyhow.Error)
      (.Err e : core.result.Result Never anyhow.Error) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

macro "quits" : tactic => `(tactic| (
  intro e s
  exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩))

/-- `?` on a method of the reader, and what comes after it. -/
macro "takes" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Does.bind $h ?_ (by quits)
  intro $v $r $w $same $is
  refine Does.as ?_ (Straight.pass rfl _)
  dsimp only))

theorem quit {ρ : Type} {s : Str} {A : anyhow.Error → Result ρ} {x : ρ} (h : A () = ok x) :
    (do let a ← core.fmt.Arguments.from_str s; let e ← anyhow.__private.format_err a; A e) = ok x :=
  (Straight.pass rfl _).trans ((Straight.pass rfl _).trans h)

theorem next_none (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) ∧ j.val = lo.val + 1 := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  refine ⟨UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]

theorem u32_end {b : ByteArray} {p n q : Nat} (h : CoreLink.Codec.u32.get b p = .ok (n,q)) : q ≤ b.size := by
  obtain ⟨_,k,pos,_,rfl,_,spelled⟩ := (CoreLink.getUnsigned_iff 32 (by decide) b p n q).1 h
  have : ∀ (cs : List UInt8) (p : Nat), cs ≠ [] → CoreLink.Spelled b p cs → p + cs.length ≤ b.size := by
    intro cs
    induction cs with
    | nil => intro _ h; exact absurd rfl h
    | cons c cs ih =>
      rintro p - ⟨⟨lt,_⟩,rest⟩
      cases cs with
      | nil => simpa using lt
      | cons d ds => have := ih (p + 1) (by simp) rest; simp at this ⊢; omega
  have := this _ p (by intro e; have := congrArg List.length e; simp at this; omega) spelled
  simpa using this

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

theorem next32_none (lo hi : Std.U32) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,h]

theorem next32_some (lo hi : Std.U32) (h : lo.val < hi.val) :
    ∃ j : Std.U32, core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) ∧ j.val = lo.val + 1 := by
  have small : lo.val < Std.U32.max := by scalar_tac
  refine ⟨UScalar.ofNatCore (ty := .U32) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]

theorem small32 (v : Std.U32) : v.val ≤ Std.Usize.max := by
  have := v.hBounds
  rcases Std.Usize.bounds_eq with h | h <;> scalar_tac

/-- `?` on a method of the reader, as `takes`, for a file that the Lean linker accepts. -/
macro "gets" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Meets.bind $h ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
  intro $v $r $w $same $is
  refine Meets.as ?_ (Straight.pass rfl _)
  try dsimp only))

/-- The same outside a loop. -/
macro "gets_last" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Meets.bind $h ?_ (by quits)
  intro $v $r $w $same $is
  refine Meets.as ?_ (Straight.pass rfl _)
  try dsimp only))

/-- A last step with something to do after it. -/
theorem Meets.whole {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : Meets r (g >>= fun x => Pure.pure x) good bad run) : Meets r g good bad run :=
  fun w q read => h w q (WasmLink.Parse.get_bind.2 ⟨w,q,read,rfl⟩)

/-- **A loop that pushes one thing for each value of a list.** -/
theorem vec_meets {α β ι : Type} {g : Get α} {same : β → α → Prop} (number : ι → Nat) {hi : ι} (few : number hi ≤ Std.Usize.max)
    {step : core.ops.range.Range ι × Reader × alloc.vec.Vec β →
      Result (ControlFlow (core.ops.range.Range ι × Reader × alloc.vec.Vec β) (Answer (alloc.vec.Vec β) × Reader))}
    (r0 : Reader)
    (turn : ∀ lo r v, number lo < number hi → v.val.length < Std.Usize.max → r.bytes = r0.bytes → Meets r g
      (fun x r' w => ∃ j v' b, x = ControlFlow.cont (⟨j,hi⟩,r',v') ∧ number j = number lo + 1 ∧ v'.val = v.val ++ [b] ∧ same b w)
      (fun x => ∃ y, x = ControlFlow.done y ∧ Fails y) (step (⟨lo,hi⟩,r,v)))
    (last : ∀ lo r v, ¬ number lo < number hi → step (⟨lo,hi⟩,r,v) = ok (.done (.Ok v,r))) (lo : ι) (zero : number lo = 0)
    (v : alloc.vec.Vec β) (empty : v.val = []) :
    Meets r0 (g.many (number hi) #[]) (Gives fun v (ws : Array α) => List.Forall₂ same v.val ws.toList) Fails (loop step (⟨lo,hi⟩,r0,v)) := by
  have := loop_meets (fun lo r (v : alloc.vec.Vec β) => (⟨lo,hi⟩,r,v)) number (number hi) (fun v r => (.Ok v,r))
    (fun found v r => List.Forall₂ same v.val found ∧ r.bytes = r0.bytes) (bad := Fails) (g := g) (step := step)
    (fun lo found v r lt len inv => by
      intro w q read
      obtain ⟨x,run,⟨r',a,b,j,v',y,rfl,jv,push,is⟩ | no⟩ := turn lo r v lt (by rw [inv.1.length_eq]; omega) inv.2 w q read
      · exact ⟨_,run,.inl ⟨r',a,b,j,v',rfl,jv,by rw [push]; exact List.rel_append inv.1 (.cons is .nil),a.trans inv.2⟩⟩
      · exact ⟨_,run,.inr no⟩)
    (fun lo v r h => last lo r v h) (number hi) lo #[] v r0 (by omega) (by simp [zero]) ⟨by rw [empty]; exact .nil,rfl⟩
  intro w q read
  obtain ⟨x,run,⟨r',a,b,v',rfl,-,is,-⟩ | no⟩ := this w q read
  · exact ⟨_,run,.inl ⟨r',a,b,v',rfl,is⟩⟩
  · exact ⟨_,run,.inr no⟩

theorem pushes {β : Type} (v : alloc.vec.Vec β) (b : β) (room : v.val.length < Std.Usize.max) :
    ∃ v', alloc.vec.Vec.push v b = ok v' ∧ v'.val = v.val ++ [b] := by
  obtain ⟨v',run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v b (by omega))
  exact ⟨v',run,by rw [is]⟩

/-- A count, after which the reader is still within its bytes. -/
theorem count_meets (r : Reader) : Meets r Codec.u32.get
    (fun x r' w => ∃ v, x = (.Ok v,r') ∧ v.val = w ∧ r'.pos.val ≤ (Slice.len r'.bytes).val) Fails (bald_wasm_binary.binary.Reader.u32 r) := by
  intro w q read
  obtain ⟨x,run,⟨r',same,at_,v,e,is⟩ | no⟩ := (u32_reads r).meets w q read
  · refine ⟨x,run,.inl ⟨r',same,at_,v,e,is,?_⟩⟩
    have := u32_end read
    rw [size_input,← same,← at_] at this
    simpa using this
  · exact ⟨x,run,.inr no⟩

end WasmParse

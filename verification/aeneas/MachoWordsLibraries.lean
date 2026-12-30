import MachoWordsRead

/-! Files, libraries and frameworks. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem Asked.move {passed up passed' up' : List Std.Usize} {n : Nat} {x : Input} {l : MachoLink.Loading} {w : Bool} (h : Asked passed up n x l w)
    (a : (∃ i ∈ passed', i.val = n) ↔ ∃ i ∈ passed, i.val = n) (b : (∃ i ∈ up', i.val = n) ↔ ∃ i ∈ up, i.val = n) : Asked passed' up' n x l w :=
  ⟨h.weak,a.trans h.reexport,b.trans h.upward,h.whole,h.ordinary⟩

theorem Same.move {passed up passed' up' : List Std.Usize} {n : Nat} {x : Input} {r : MachoLink.Request} (h : Same passed up n x r)
    (a : (∃ i ∈ passed', i.val = n) ↔ ∃ i ∈ passed, i.val = n) (b : (∃ i ∈ up', i.val = n) ↔ ∃ i ∈ up, i.val = n) : Same passed' up' n x r := by
  cases r with
  | path p w l => exact ⟨h.1,h.2.move a b⟩
  | named p w l => exact ⟨h.1,h.2.move a b⟩
  | framework p l => exact ⟨h.1,h.2.move a b⟩

/-- One more input for one more request. -/
theorem request_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : Input} {r : MachoLink.Request} {v : alloc.vec.Vec Input}
    {needed passed up : alloc.vec.Vec Std.Usize} (e : v.val = s.input.inputs.val ++ [x]) (new : Same passed.val up.val s.input.inputs.val.length x r)
    (a : ∀ n < s.input.inputs.val.length, (∃ i ∈ passed.val, i.val = n) ↔ ∃ i ∈ s.macho.reexport_inputs.val, i.val = n)
    (b : ∀ n < s.input.inputs.val.length, (∃ i ∈ up.val, i.val = n) ↔ ∃ i ∈ s.macho.upward_inputs.val, i.val = n)
    (a' : ∀ i ∈ passed.val, i.val < s.input.inputs.val.length+1) (b' : ∀ i ∈ up.val, i.val < s.input.inputs.val.length+1) :
    Means m0 { s with input := { s.input with inputs := v }, macho := { s.macho with needed_inputs := needed, reexport_inputs := passed, upward_inputs := up } } (o.request r) := by
  have size := M.size
  refine { M with size := ?_, requests := ?_, early := ⟨fun i m => ?_,fun i m => ?_⟩ }
  · simp [MachoLink.Options.request,e,size]
  · intro n y q h1 h2
    simp only [e] at h1
    simp only [MachoLink.Options.request] at h2
    rcases Nat.lt_trichotomy n s.input.inputs.val.length with l | rfl | l
    · rw [List.getElem?_append_left l] at h1
      rw [Array.getElem?_push_lt (by omega)] at h2
      exact (M.requests n y q h1 (by rw [Array.getElem?_eq_getElem (by omega)]; exact h2)).move (a n l) (b n l)
    · rw [List.getElem?_append_right (Nat.le_refl _)] at h1
      rw [size,Array.getElem?_push_size] at h2
      simp at h1
      cases h2; subst h1; exact new
    · rw [List.getElem?_eq_none (by simp; omega)] at h1; cases h1
  · have := a' i m; simp [MachoLink.Options.request]; omega
  · have := b' i m; simp [MachoLink.Options.request]; omega

theorem input_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {direct : Bool} {k : InputKind} {x : Input}
    (run : InputState.input direct s.input k = ok x) : x.kind = k ∧ x.weak = false ∧ x.whole_archive = false ∧
      x.script_applied = false ∧ x.lazy = false ∧ x.binary = false ∧ x.link_static = false := by
  obtain ⟨p1,p2,p3,p4,g,p5⟩ := M.plain
  unfold InputState.input at run
  simp only [p4,p5,bind_ok,bind_tc_ok] at run
  rw [← given run]
  exact ⟨rfl,rfl,p1,rfl,rfl,p2,p3⟩

/-- A list of inputs with one more, at the end of all inputs. -/
theorem listed {l l' : alloc.vec.Vec Std.Usize} {n : Nat} {i : Std.Usize} (e : l'.val = l.val ++ [i]) (at_ : i.val = n) (small : ∀ i ∈ l.val, i.val < n) :
    (∀ k < n, (∃ i ∈ l'.val, i.val = k) ↔ ∃ i ∈ l.val, i.val = k) ∧ (∀ i ∈ l'.val, i.val < n+1) ∧ ∃ i ∈ l'.val, i.val = n := by
  refine ⟨fun k lt => ⟨?_,?_⟩,?_,⟨i,by rw [e]; simp,at_⟩⟩
  · rintro ⟨x,m,rfl⟩
    rw [e,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · exact ⟨x,m,rfl⟩
    · omega
  · rintro ⟨x,m,h⟩; exact ⟨x,by rw [e]; exact List.mem_append_left _ m,h⟩
  · intro x m
    rw [e,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · have := small x m; omega
    · omega

theorem unlisted {l : alloc.vec.Vec Std.Usize} {n : Nat} (small : ∀ i ∈ l.val, i.val < n) : ¬ ∃ i ∈ l.val, i.val = n := by
  rintro ⟨x,m,h⟩; have := small x m; omega

/-- One more input without a list. -/
theorem push_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : Input} {r : MachoLink.Request} {v : alloc.vec.Vec Input}
    (e : alloc.vec.Vec.push s.input.inputs x = ok v) {l : MachoLink.Loading} {w : Bool} (ll : l = .weak ∨ l = .regular)
    (x1 : x.weak = (l == .weak)) (x2 : x.whole_archive = w) (x3 : x.script_applied = false ∧ x.lazy = false ∧ x.binary = false ∧ x.link_static = false)
    (same : ∀ passed up n, Asked passed up n x l w → Same passed up n x r) : Means m0 { s with input := { s.input with inputs := v } } (o.request r) := by
  have early := M.early
  rw [← M.size] at early
  refine request_ok s M (pushed e) (same _ _ _ ⟨x1,?_,?_,x2,x3⟩) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun i m => Nat.lt_succ_of_lt (early.1 i m)) (fun i m => Nat.lt_succ_of_lt (early.2 i m))
  · exact ⟨fun k => absurd k (unlisted early.1),fun k => by rcases ll with rfl | rfl <;> cases k⟩
  · exact ⟨fun k => absurd k (unlisted early.2),fun k => by rcases ll with rfl | rfl <;> cases k⟩

open bald_args_parse_macho.library in
theorem use_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {how : Use} {l : MachoLink.Loading}
    (pair : (how,l) ∈ [(Use.Weak,.weak),(Use.Needed,.regular),(Use.Reexport,.reexport),(Use.Upward,.upward)]) {k : InputKind} {r : MachoLink.Request}
    (same : ∀ passed up n x, x.kind = k → Asked passed up n x l false → Same passed up n x r) {q} (run : Use.push how s.input s.macho k = ok q) :
    Means m0 { s with input := q.1, macho := q.2 } (o.request r) := by
  have early := M.early
  rw [← M.size] at early
  have len : (alloc.vec.Vec.len s.input.inputs).val = s.input.inputs.val.length := by simp
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
  unfold Use.push at run
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only at run
  · peel run with x xe
    peel run with v ve
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    exact push_ok s M ve (.inl rfl) rfl x3 x4 fun _ _ _ a => same _ _ _ _ x1 a
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun i m => Nat.lt_succ_of_lt (early.1 i m)) (fun i m => Nat.lt_succ_of_lt (early.2 i m))
    · exact ⟨fun k => absurd k (unlisted early.1),fun k => by cases k⟩
    · exact ⟨fun k => absurd k (unlisted early.2),fun k => by cases k⟩
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    obtain ⟨a,b,c⟩ := listed (pushed ne) len early.1
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) a (fun _ _ => Iff.rfl) b (fun i m => Nat.lt_succ_of_lt (early.2 i m))
    · exact ⟨fun _ => rfl,fun _ => c⟩
    · exact ⟨fun k => absurd k (unlisted early.2),fun k => by cases k⟩
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    obtain ⟨a,b,c⟩ := listed (pushed ne) len early.2
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) (fun _ _ => Iff.rfl) a (fun i m => Nat.lt_succ_of_lt (early.1 i m)) b
    · exact ⟨fun k => absurd k (unlisted early.1),fun k => by cases k⟩
    · exact ⟨fun _ => rfl,fun _ => c⟩

end bald_args_macho_words

import SystemLinkProofs

/-! What a successful link with a placement script says about the script.
The audit runs it once more on the finished layout. A statement that
fails leaves a message behind, so a run without one carried out every
statement, with the values that the output has. -/
namespace SystemLink.Scripted
open Std Relr.Dynamic
open Relr.Dynamic.Script (Tree Later)

theorem State.fail_some (s : State) (m : String) : (s.fail m).problem ≠ none := by
  cases h : s.problem <;> simp [State.fail,h]

/-- One step of a run that ends well started well. -/
private def Clean {α β : Type} (f : α → State) (g : β → State) (a : α) (b : β) : Prop :=
  (g b).problem = none → (f a).problem = none

private theorem fold_clean {α β : Type} (f : α → State) (step : α → β → α)
    (each : ∀ a b, (f (step a b)).problem = none → (f a).problem = none) :
    ∀ (xs : List β) (a : α), (f (xs.foldl step a)).problem = none → (f a).problem = none
  | [], _, h => h
  | x::xs, a, h => each a x (fold_clean f step each xs _ h)

private theorem member_clean (sub : Option Nat) (w : Work) (m : Member)
    (h : (w.member sub m).state.problem = none) : w.state.problem = none := by
  unfold Work.member Work.advance at h
  dsimp only at h
  split at h <;> exact h

private theorem item_clean (c : Context) (next : Nat) (w : Work) (i : Item)
    (h : (w.item c next i).state.problem = none) : w.state.problem = none := by
  unfold Work.item at h
  cases i with
  | assign a =>
    dsimp only at h
    split at h
    · exact h
    split at h
    · exact absurd h (State.fail_some _ _)
    split at h
    · exact h
    split at h
    · exact absurd h (State.fail_some _ _)
    exact h
  | check t m =>
    dsimp only at h
    split at h
    · exact absurd h (State.fail_some _ _)
    split at h
    · exact h
    exact absurd h (State.fail_some _ _)
  | fill t =>
    dsimp only at h
    split at h
    · exact absurd h (State.fail_some _ _)
    exact h
  | bytes n t =>
    dsimp only at h
    split at h
    · exact absurd h (State.fail_some _ _)
    exact h
  | select _ => exact h

private theorem part_clean (c : Context) (next : Nat) (sub : Option Nat) (w : Work) (p : Part)
    (h : (w.part c next sub p).state.problem = none) : w.state.problem = none := by
  cases p with
  | item i => exact item_clean c next w i h
  | members ms => exact fold_clean Work.state (Work.member sub) (member_clean sub) ms w h

private theorem parts_clean (c : Context) (next : Nat) (sub : Option Nat) (ps : List Part) (w : Work)
    (h : (ps.foldl (Work.part c next sub) w).state.problem = none) : w.state.problem = none :=
  fold_clean Work.state (Work.part c next sub) (part_clean c next sub) ps w h

private theorem finish_clean {m : Machine} {before e : Script.Env} {cmd : Script.Command} {o : Output} {ms : List Member} {at_ : Berth}
    {w : Work} (h : (finish m before e cmd o ms at_ w).problem = none) : w.state.problem = none := by
  unfold finish at h
  dsimp only at h
  split at h
  · exact h
  split at h
  · exact h
  split at h
  · exact absurd h (State.fail_some _ _)
  · exact h

private theorem place_clean (c : Context) (next : Nat) (s : State) (o : Output) (ps : List Part)
    (h : (place c next s o ps).problem = none) : s.problem = none := by
  unfold place at h
  dsimp only at h
  split at h
  · exact absurd h (State.fail_some _ _)
  · exact parts_clean _ _ _ _ _ (finish_clean h)

theorem run_clean (c : Context) (next : Nat) (s : State) (x : Step)
    (h : (x.run c next s).problem = none) : s.problem = none := by
  unfold Step.run at h
  cases x with
  | assign a =>
    dsimp only at h
    split at h
    · exact h
    split at h
    · exact absurd h (State.fail_some _ _)
    split at h
    · exact h
    split at h <;> split at h <;> exact h
  | check t m =>
    dsimp only at h
    split at h
    · exact absurd h (State.fail_some _ _)
    split at h
    · exact h
    exact absurd h (State.fail_some _ _)
  | output o ps =>
    dsimp only at h
    split at h
    · exact h
    exact place_clean c next s o ps h

theorem execute_append (c : Context) (s : State) (pre : List Step) (x : Step) (post : List Step) :
    ∃ before, (before.problem = none → s.problem = none) ∧
      execute c s (pre ++ x::post) = execute c (x.run c (following post) before) post := by
  induction pre generalizing s with
  | nil => exact ⟨s,id,rfl⟩
  | cons p pre ih =>
    obtain ⟨before,clean,eq⟩ := ih (p.run c (following (pre ++ x::post)) s)
    exact ⟨before,fun h => run_clean c _ s p (clean h),by simpa [execute] using eq⟩

theorem execute_clean (c : Context) (s : State) (xs : List Step)
    (h : (execute c s xs).problem = none) : s.problem = none := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact run_clean c _ s x (ih _ h)

/-- Each assertion between output sections held where it stands. -/
theorem asserted {f : Final} {l : Layout} (ok : f.Holds l) {pre post : List Step} {t : Tree} {m : String}
    (at_ : f.context.steps = pre ++ .check t m :: post) :
    ∃ s : State, holds f.context s.env (following post) t = some true := by
  have clean := ok.1
  unfold Context.run at clean
  rw [at_] at clean
  obtain ⟨s,_,eq⟩ := execute_append f.context _ pre (.check t m) post
  rw [eq] at clean
  have here := execute_clean _ _ _ clean
  refine ⟨s,?_⟩
  unfold Step.run at here
  dsimp only at here
  split at here
  · exact absurd here (State.fail_some _ _)
  · rename_i b h
    cases b with
    | true => exact h
    | false => exact absurd here (by simpa using State.fail_some _ _)

/-- An assignment gives its symbol the value of its expression, at the
place where it stands, unless an earlier offer of the name counts. -/
theorem assigned {f : Final} {l : Layout} (ok : f.Holds l) {pre post : List Step} {a : Assign}
    (at_ : f.context.steps = pre ++ .assign a :: post) (named : a.name ≠ ".") :
    ∃ s : State, (a.provide = true ∧ (s.env.symbols.lookup a.name).isSome = true) ∨
      ∃ v, value f.context s.env (following post) a.value = some v ∧
        ((Step.assign a).run f.context (following post) s).env.symbols.lookup a.name = some v := by
  have clean := ok.1
  unfold Context.run at clean
  rw [at_] at clean
  obtain ⟨s,_,eq⟩ := execute_append f.context _ pre (.assign a) post
  rw [eq] at clean
  have here := execute_clean _ _ _ clean
  refine ⟨s,?_⟩
  by_cases offered : (a.provide && (s.env.symbols.lookup a.name).isSome) = true
  · exact .inl (by simpa using offered)
  right
  unfold Step.run at here ⊢
  simp only [offered,Bool.false_eq_true,ite_false] at here ⊢
  cases h : value f.context s.env (following post) a.value with
  | none =>
    rw [h] at here
    exact absurd here (State.fail_some _ _)
  | some v =>
    refine ⟨v,rfl,?_⟩
    simp [named,define]

end SystemLink.Scripted

namespace SystemLink
open Scripted

/-- Relocations against a symbol of the script use its final value. -/
theorem script_symbol {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {f : Final} (scripted : x.script = some f)
    {name : String} {n : Nat} {owner : Option String}
    (mem : (name,n,owner) ∈ (f.context.run (some f.later) f.headers).env.symbols)
    {k : Key} {moves : Bool} (place : x.plan.place k = .layout moves) (label : x.plan.label k = name) :
    x.defined k = n := by
  have found := (h.script f (by simp [scripted])).2.2.2.1 _ mem
  simp only [Image.defined,place,label]
  unfold Image.boundary
  simp only [found]

/-- A boot loader that copies each segment to its physical address puts a
section where the script's load address says. -/
theorem load_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {s : OutputSection}
    (mem : s ∈ x.layout.sections) (solid : s.solid = true) (some_ : s.size ≠ 0) :
    ∃ p ∈ v.physical, p.1.kind = 1 ∧ p.1.vaddr ≤ s.addr ∧ s.addr+s.size ≤ p.1.vaddr+p.1.memsz ∧
      p.2+(s.addr-p.1.vaddr) = s.load := by
  have row := h.physical s (Array.mem_toList_iff.mpr mem) solid some_
  obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp row
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨p,hp,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

/-- Data statements and fill patterns are in the file, at their address. -/
theorem literal_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {s : OutputSection}
    (mem : s ∈ x.layout.sections) (stored : s.zero = false) {off : Nat} {data : ByteArray}
    (item : (off,data) ∈ s.data) :
    ∃ p, v.offset b (s.addr+off) data.size = some p ∧ (b.extract p (p+data.size)).data = data.data := by
  obtain ⟨p,hp,eq⟩ := h.literal s (Array.mem_toList_iff.mpr mem) stored _ (Array.mem_toList_iff.mpr item)
  exact ⟨p,hp,eq⟩

/-- Every linked image with a script has a run of it without a failure. -/
theorem scripted_sound {x : Image} {b : ByteArray} (ok : x.emit = .ok b) {f : Final} (scripted : x.script = some f) :
    f.Holds x.layout := by
  obtain ⟨_,_,facts⟩ := link_sound ok
  exact facts.script f (by simp [scripted])

end SystemLink

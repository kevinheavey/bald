import DynNamespaceContinuity

/-! Connect a replay to the transitions at every prefix. Compare any
two snapshots, including those separated by arbitrary changes to the
global and local scopes. -/
namespace Relr.Dynamic.Namespace
open Elf

variable {c : Catalog}

inductive Across : State c → State c → Prop where
  | refl {st} (valid : Valid st) : Across st st
  | next {st u t op e} (past : Across st u) (move : Transition u op e t)
      (ready : Valid t) : Across st t

inductive History : State c → List Op → Log c → Prop where
  | empty {st} (valid : Valid st) : History st [] []
  | next {st t op e ops log} (old : Valid st) (move : Transition st op e t)
      (rest : History t ops log) : History st (op::ops) ((e,t)::log)

/-- Snapshot after exactly n operations. All theorems use n ≤ log.length. -/
def after (st : State c) (log : Log c) : Nat → State c
  | 0 => st
  | i+1 => (log[i]?.map Prod.snd).getD st

variable {st t : State c} {ops : List Op} {log : Log c} {i j : Nat} {f g : Frame c}

theorem history (valid : Valid st) (ok : run st ops = .ok log) : History st ops log := by
  induction ops generalizing st log with
  | nil => cases ok; exact .empty valid
  | cons op ops ih =>
    rw [run] at ok
    obtain ⟨⟨e,t⟩,move,ok⟩ := Dir.bound ok
    obtain ⟨tail,rest,ok⟩ := Dir.bound ok
    cases ok
    exact .next valid (validated move).1 (ih (validated move).2 rest)

theorem replay (ok : run (c := c) {} ops = .ok log) : History {} ops log :=
  history (empty c) ok

theorem History.initial (h : History st ops log) : Valid st := by cases h <;> assumption

theorem History.length (h : History st ops log) : log.length = ops.length := by
  induction h with
  | empty => rfl
  | next _ _ _ ih => simp [ih]

theorem after_cons {e : Event} (bound : i ≤ log.length) :
    after st ((e,t)::log) (i+1) = after t log i := by
  cases i with
  | zero => rfl
  | succ i =>
    have lt : i < log.length := by omega
    simp [after,List.getElem?_eq_getElem lt]

theorem History.atIndex (h : History st ops log) (bound : i < log.length) :
    ∃ op e, ops[i]? = some op ∧ log[i]? = some (e,after st log (i+1)) ∧
      Transition (after st log i) op e (after st log (i+1)) ∧ Valid (after st log (i+1)) := by
  induction h generalizing i with
  | empty => simp at bound
  | @next st t op e ops log old move rest ih =>
    cases i with
    | zero => exact ⟨op,e,rfl,rfl,move,rest.initial⟩
    | succ i =>
      have lt := Nat.lt_of_succ_lt_succ bound
      rw [after_cons (Nat.le_of_lt lt),after_cons (Nat.succ_le_of_lt lt)]
      exact ih lt

theorem History.valid (h : History st ops log) (bound : i ≤ log.length) :
    Valid (after st log i) := by
  cases i with
  | zero => exact h.initial
  | succ i =>
    obtain ⟨_,_,_,_,_,ok⟩ := h.atIndex (Nat.lt_of_succ_le bound)
    exact ok

theorem History.interval (h : History st ops log) (ord : i ≤ j) (bound : j ≤ log.length) :
    Across (after st log i) (after st log j) := by
  induction j with
  | zero =>
    have same : i = 0 := by omega
    rw [same]
    exact .refl h.initial
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same]
      exact .refl (h.valid bound)
    obtain ⟨_,_,_,_,move,ok⟩ := h.atIndex (Nat.lt_of_succ_le bound)
    exact .next (ih (by omega) (by omega)) move ok

theorem Across.states (h : Across st t) :
    Valid st ∧ Valid t ∧ st.serial ≤ t.serial := by
  induction h with
  | refl valid => exact ⟨valid,valid,Nat.le_refl _⟩
  | next _ move ready ih => exact ⟨ih.1,ready,Nat.le_trans ih.2.2 move.clock⟩

theorem Across.survives (h : Across st t)
    (before : f ∈ st.frames) (later : g ∈ t.frames)
    (name : f.key = g.key) (gen : f.generation = g.generation) :
    Carries f g ∧ ∀ x ∈ st.frames, x.key ∈ f.node.needed → ∃ y ∈ t.frames, Carries x y := by
  induction h generalizing g with
  | refl valid =>
    have same := Option.some.inj ((valid.lookup.mpr ⟨before,name⟩).symm.trans
      (valid.lookup.mpr ⟨later,rfl⟩))
    subst g
    exact ⟨.refl _,fun x mem _ => ⟨x,mem,.refl _⟩⟩
  | @next u t op e past move ready ih =>
    obtain ⟨start,mid,le⟩ := past.states
    have limit := (start.listed.2.2.2 _ before).2.1
    obtain ⟨prev,mem,keep⟩ := move.backward mid ready later (gen ▸ Nat.le_trans limit le)
    obtain ⟨left,held⟩ := ih mem (name.trans keep.key.symm) (gen.trans keep.generation.symm)
    have both := left.trans keep
    refine ⟨both,?_⟩
    intro x hx pin
    obtain ⟨y,hy,xy⟩ := held x hx pin
    have live := (ready.listed.2.2.2 g later).2.2.1 _ (both.needed pin)
    obtain ⟨z,hz,yz⟩ := move.forward mid hy (xy.key ▸ live)
    exact ⟨z,hz,xy.trans yz⟩

/-- Installed jump targets and their providers keep the same mapping
generation until the consumer itself is retired. -/
theorem History.cached (h : History st ops log) (ord : i ≤ j) (bound : j ≤ log.length)
    (old : f ∈ (after st log i).frames) (current : g ∈ (after st log j).frames)
    (name : f.key = g.key) (gen : f.generation = g.generation)
    {a : Nat} {s : Symbol} (jump : ⟨a,.jump s⟩ ∈ f.obj.rs)
    (done : f.image.slots.pending a = false) :
    g.image.slots.pending a = false ∧
    peek 8 g.image.slots.mem a = peek 8 f.image.slots.mem a ∧
    ∀ xs k, installed f.policy c.config.bindNot f.obj f.symbols f.calls a = some xs →
      provider f.policy xs s = some k →
      ∃ x ∈ (after st log i).frames, x.key = k ∧
        ∃ y ∈ (after st log j).frames, y.key = k ∧ y.generation = x.generation := by
  have span := h.interval ord bound
  obtain ⟨both,held⟩ := span.survives old current name gen
  obtain ⟨kept,same⟩ := both.cached jump done
  refine ⟨kept,same,?_⟩
  intro xs k eq win
  have pin := f.trace.boundPin jump eq win
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (span.states.1.resident.mpr (span.states.1.pinned old pin))
  obtain ⟨y,hy,retained⟩ := held x mem (List.mem_append_right _ pin)
  exact ⟨x,mem,rfl,y,hy,retained.key.symm,retained.generation.symm⟩

end Relr.Dynamic.Namespace

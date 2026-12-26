import DriverMarksTargets
import LinkRoutesMir

/-! Stream 82. The two calls need agree only on the swept live mask.
The decoded targets, unlike the parallel worklists, can be compared exactly. -/
namespace DriverMarks
open LinkRoutes

abbrev Mask := Nat → Nat → Bool
abbrev Roots := Id → Prop
abbrev Targets := Nat → Nat → Option Id

/-- Work with the decoded dense rows of TargetRows.table_exact. For a file f,
ref f k gives the symbol of the kth set bit (none for missing or out-of-range
rows). Honest caches, size bounds, correct recorded hints and success of the
two translations remain obligations when interpreting the calls. -/
structure Prepared where
  binding : Binding
  home : Id → Option Id
  slot : Nat → Nat → Option Nat
  valid : ∀ f n i, slot f n = some i → i < binding.mid.length
  ref : Nat → Nat → Option Nat
  entry : Bytes

def Prepared.early (p : Prepared) : Targets := fun f k =>
  ((p.ref f k).bind (p.slot f)).bind (answer p.binding.mid p.home)

def Prepared.bound (p : Prepared) : Targets := fun f k =>
  ((p.ref f k).bind fun n => checked p.binding.final (p.slot f n)).bind (answer p.binding.final p.home)

/-- The membership test obtained by expanding Tabled for the entry.
A name absent in mid can be added in the final table. -/
def Prepared.root (p : Prepared) (gs : Table) (s : Id) :=
  ∃ sym, (p.entry,some sym) ∈ gs ∧ p.home sym = some s

theorem Prepared.lookup_root (p : Prepared) (gs : Table) (lookup : Bytes → Option Nat)
    (tabled : ∀ n (i : Nat), lookup n = some i ↔ ∃ g, gs[i]? = some g ∧ g.1 = n) (s : Id) :
    (lookup p.entry).bind (answer gs p.home) = some s ↔ p.root gs s := by
  constructor
  · intro h
    obtain ⟨i,at_,called⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n,defn⟩,row,rfl⟩ := (tabled _ _).mp at_
    rw [answer,row,Option.bind_some] at called
    cases defn with
    | none => cases called
    | some sym => exact ⟨sym,List.mem_of_getElem? row,called⟩
  · rintro ⟨sym,mem,found⟩
    obtain ⟨i,row⟩ := List.getElem?_of_mem mem
    rw [(tabled _ i).mpr ⟨_,row,rfl⟩,Option.bind_some,answer,row]
    exact found

/-- SameTargets.tables_agree at the section projection. Even the extra
range test in FinalDefinitions cannot remove a referenced slot. -/
theorem Prepared.targets (p : Prepared) : p.early = p.bound := by
  funext f k
  have a := p.binding.agree _ p.home (p.valid f)
  unfold early bound
  cases p.ref f k with
  | none => rfl
  | some n =>
    simp only [Option.bind_some,← a.slots]
    cases h : p.slot f n with
    | none => rfl
    | some i => exact a.sections i (p.valid f n i h)

theorem Prepared.entry_kept (p : Prepared) (s : Id) (h : p.root p.binding.mid s) :
    p.root p.binding.final s := by
  obtain ⟨sym,mem,home⟩ := h
  obtain ⟨i,row⟩ := List.getElem?_of_mem mem
  exact ⟨sym,List.mem_of_getElem? (p.binding.stable i _ row),home⟩

/-- The inputs to MarkOrder.marking_exact. Frames and the graph may
inspect the packed targets. Pins, late roots, metadata and the sweep
use the same objects, discard masks and final resolution. -/
structure Graph where
  frames : Targets → Roots
  pins : Roots
  late : Roots
  edge : Targets → Id → Id → Prop
  names : Roots → Roots
  sweep : Roots → Option Mask

/-- LateMarks.Least, written with predicates so it needs no mathlib. -/
def Graph.least (g : Graph) (ts : Targets) (roots : Roots) : Roots := fun s =>
  ∀ t : Roots, (∀ a, roots a → t a) → (∀ a b, g.edge ts a b → t a → t b) →
    (∀ a, g.names t a → t a) → t s

def Graph.roots (g : Graph) (ts : Targets) (entry : Roots) : Roots :=
  fun s => ((g.frames ts s ∨ g.pins s) ∨ entry s) ∨ g.late s

/-- A parallel drain with its FDE fixpoint. The two directions of
Drain.closure and ConditionalEdges.fixpoint_exact give these properties:
no root is lost, and every new mark follows a path from a root. The final
graph can add marker edges. No scheduling or queue order occurs here. -/
inductive Path (edge : Id → Id → Prop) (start : Roots) : Id → Prop
  | root {a} : start a → Path edge start a
  | next {a b} : Path edge start a → edge a b → Path edge start b

structure Drained (g : Graph) (ts : Targets) (start held : Roots) : Prop where
  keeps : ∀ a, start a → held a
  reached : ∀ a, held a → Path (g.edge ts) start a

def initial (g : Graph) (ts : Targets) (entry : Roots) : Roots :=
  fun a => (g.frames ts a ∨ g.pins a) ∨ entry a

/-- The two projected conclusions used for gc_drain. The first is
Drain.closure for ordinary edges. The second is ConditionalEdges.fixpoint_exact
for the armed groups. In the final graph additional marker groups can fire. -/
def DrainRun (g : Graph) (ts : Targets) (start held : Roots) :=
  ∃ (follows kept : Id → Id → Prop) (first : Roots),
    (∀ a b, kept a b ∨ follows a b → g.edge ts a b) ∧
    first = Path follows start ∧ held = Path (fun a b => kept a b ∨ follows a b) first

theorem DrainRun.drained {g ts start held} (run : DrainRun g ts start held) :
    Drained g ts start held := by
  obtain ⟨follows,kept,_,sub,rfl,rfl⟩ := run
  refine ⟨fun _ h => .root (.root h),?_⟩
  intro n h
  induction h with
  | root path =>
    induction path with
    | root h => exact .root h
    | next _ e ih => exact .next ih (sub _ _ (.inr e))
  | next _ e ih => exact .next ih (sub _ _ e)

/-- Roots left by the first drain can replace the initial roots in
LateMarks.Least, even if metadata or new edges cause further marking. -/
theorem drain_finish {g : Graph} {ts : Targets} {start held : Roots}
    (d : Drained g ts start held) :
    g.least ts (fun a => held a ∨ g.late a) = g.least ts (fun a => start a ∨ g.late a) := by
  funext s
  apply propext
  constructor
  · intro h t inc closed named
    apply h t _ closed named
    rintro n (marked | late)
    · have path := d.reached n marked
      clear marked
      induction path with
      | root r => exact inc _ (.inl r)
      | next _ edge ih => exact closed _ _ edge ih
    · exact inc _ (.inr late)
  · exact fun h t inc => h t fun n r => inc n (r.imp_left (d.keeps n))

theorem same_marks (p : Prepared) (g : Graph)
    (recheck : ∀ s, p.root p.binding.final s → g.late s) {held : Roots}
    (drained : Drained g p.early (initial g p.early (p.root p.binding.mid)) held) :
    g.least p.early (fun a => held a ∨ g.late a) =
      g.least p.bound (g.roots p.bound (p.root p.binding.final)) := by
  rw [drain_finish drained,p.targets]
  apply congrArg (g.least p.bound)
  funext s
  apply propext
  constructor
  · exact fun h => h.imp_left fun r => r.imp_right (p.entry_kept s)
  · rintro ((old | entry) | late)
    · exact .inl (.inl old)
    · exact .inr (recheck s entry)
    · exact .inr late

variable {T : Types} (c : Calls T) (files : T.Files) (args : T.Args)

/-- Fixed interpretations of the driver values. Read the marks at both
boundaries, independently of the result of the other route. -/
structure View (T : Types) where
  prepare : T.Settings → List T.Object → T.Dropped → T.Winners → T.Edges → T.Binding → Prepared
  graph : T.Settings → List T.Object → T.Dropped → T.Edges → T.Binding → Graph
  held : T.Marks → Roots

/-- The driver owes extraction of Guard from overlaps and the translated
runs for the ordinary GNU static case (no scripts, DSOs, wrapping, defsyms
or just-symbols). The last two clauses use LateMarks.mark_late_exact and
MarkOrder.marking_exact respectively, observed by the same sweep. -/
def Runs (v : View T) := ∀ x xs raw us d s e b, c.openInputs files args = some (x,xs) → c.select files x xs = some raw →
    raw.mapM c.parse = some us → c.comdat x us = some d → c.globals x us = some s → c.edges x us = some e →
    c.overlaps x us (c.winners x us d s) = true → c.bind x us d (c.winners x us d s) = some b →
    let w := c.winners x us d s
    let p := v.prepare x us d w e b
    let g := v.graph x us d e b
    let m := c.markEarly x us d w e
    let r := c.drain us m
    (∀ n, p.root p.binding.final n → g.late n) ∧
    v.held m = initial g p.early (p.root p.binding.mid) ∧
    DrainRun g p.early (v.held m) (v.held r) ∧
    c.finishMarks x us d b r = g.sweep (g.least p.early (fun a => v.held r a ∨ g.late a)) ∧
    c.collect x us d b e = g.sweep (g.least p.bound (g.roots p.bound (p.root p.binding.final)))

/-- Exactly LinkRoutes.Faithful.overlap, including both Option results. -/
theorem overlap {v : View T} (runs : Runs c files args v) :
    ∀ x xs raw us d s e b, c.openInputs files args = some (x,xs) → c.select files x xs = some raw →
    raw.mapM c.parse = some us → c.comdat x us = some d → c.globals x us = some s → c.edges x us = some e →
    c.overlaps x us (c.winners x us d s) = true → c.bind x us d (c.winners x us d s) = some b →
    c.finishMarks x us d b (c.drain us (c.markEarly x us d (c.winners x us d s) e)) = c.collect x us d b e := by
  intro x xs raw us d s e b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨recheck,start,drain,finish,collect⟩ := runs x xs raw us d s e b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [start] at drain
  rw [finish,collect,same_marks _ _ recheck drain.drained]

/-- Plug the result into the actual field. Stream 82 makes no claim about
the independent writers. -/
theorem faithful {v : View T} (runs : Runs c files args v)
    (apart : ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o → Stage.assign c p = some a →
    c.contents p.settings p.files p.binding o a = some one → c.dynamic p.settings p.files p.binding o a = some two →
    c.unwind p.settings p.files p.binding o a = some three → c.tables p.settings p.files p.binding o a = some four →
    c.headers p.settings p.files p.binding o a = some five → Apart [one.inputs,two,three,one.notes,four,five]) : Faithful c files args where
  overlap := overlap c files args runs
  apart := apart

#print axioms Prepared.lookup_root
#print axioms Prepared.targets
#print axioms DrainRun.drained
#print axioms drain_finish
#print axioms same_marks
#print axioms overlap
#print axioms faithful
end DriverMarks

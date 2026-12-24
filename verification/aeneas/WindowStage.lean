import LayoutStage
import LoadCosts
import TlsStage
import RunPacking

/-! The last field of `Addressed`: the program lies in one window near its base (`Compact`). Its size follows from those of the
output sections, so what is left is that Bald's tables and padding stay below what `room` allows (`Sparing`). -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkPlan LinkReference
namespace WindowStage
open BaldStage
variable {d : Demand} {m : Match} {σ : Type} [bald_output_apply_types.Foreign σ] {b : Binding σ} {s : Sections} {sizes : List Nat} {t : Target} {g : Plan} {a : Addresses}

/-- Everything that the program loads lies between `base` and `top`. -/
structure Window (a : Addresses) (g : Plan) (ps : List Part) (base top : Nat) : Prop where
  sections : ∀ p ∈ ps, ∀ o, a.outputs[(g.place p.block.id).1]? = some o → base ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ top
  loads : ∀ h ∈ a.loads, base ≤ h.segment.vaddr ∧ h.segment.vaddr + h.segment.memsz ≤ top
  block : ∀ h ∈ a.block, base ≤ h.vaddr ∧ Relr.Dynamic.TlsLayout.Mir.threadPointer h ≤ top

theorem whole_parts (g : Plan) (t : Target) (block : Tls.Audit.Template) {p : Part} (mem : p ∈ (g.whole t block).parts) : p ∈ g.parts t := by
  unfold Plan.whole at mem
  unfold Plan.parts
  split at mem
  · exact List.mem_append_left _ mem
  · exact mem

/-- **The field `compact`.** -/
theorem compact (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (same : a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val)
    {base top : Nat} (window : Window a g (g.parts t) base top) (near : base ≤ 2^22)
    (sparing : top ≤ base + Equivalence.room (g.whole t a.block)) :
    Equivalence.Compact (g.whole t a.block) (g.layout a t) a.loads a.block := by
  refine ⟨base,near,fun p mem => ?_,fun h mem _ => ?_,fun h mem => ?_⟩
  · have mem := whole_parts g t a.block mem
    obtain ⟨⟨o,here,inside,-⟩⟩ := fits arranged merged mem
    have lt : (g.place p.block.id).1 < a.outputs.length := by rw [same.1]; exact (List.getElem?_eq_some_iff.mp here).1
    have here' := List.getElem?_eq_getElem lt
    have size := (same.2 _ _ _ here here').2.2.1
    obtain ⟨lo,hi⟩ := window.sections p mem _ here'
    rw [at_part merged mem]
    unfold Plan.base
    rw [here']
    dsimp only
    omega
  · have := window.loads h mem; omega
  · have := window.block h mem; omega

open Relr.Dynamic Relr.Dynamic.TlsLayout in
/-- The alignment of the thread-local block is a power of two, as those of its sections. -/
theorem power (ss : List Mir.Section) (h : Mir.Acc) (one : ∃ n, h.align = 2^n) (each : ∀ s ∈ ss, ∃ n, s.align = 2^n) :
    ∃ n, (ss.foldl Mir.advance h).align = 2^n := by
  induction ss generalizing h with
  | nil => exact one
  | cons s ss ih =>
    refine ih _ ?_ fun x m => each x (List.mem_cons_of_mem _ m)
    show ∃ n, max h.align s.align = 2^n
    rcases Nat.le_total h.align s.align with le|le
    · rw [Nat.max_eq_right le]; exact each s List.mem_cons_self
    · rw [Nat.max_eq_left le]; exact one

open Relr.Dynamic.TlsLayout in
/-- **The thread-local block.** It starts above `low`, and its thread pointer passes the end of memory by what `.tbss` needs
and one alignment `most`. -/
theorem block {low top over most : Nat} (held : LayoutStage.Held low top over a)
    (header : a.block = Mir.layout false (a.outputs.map TlsStage.view))
    (threads : ∀ o ∈ a.outputs, o.flags.val.testBit 10 → o.size.val ≠ 0 →
      o.flags.val.testBit 1 ∧ (∃ n, o.align.val = 2^n) ∧ o.align.val ≤ most)
    (some_ : 1 ≤ most) (small : top + over + most < Mir.limit) {h : Mir.Header} (mem : h ∈ a.block) :
    low ≤ h.vaddr ∧ Mir.threadPointer h ≤ top + over + most := by
  have out : Mir.layout false (a.outputs.map TlsStage.view) = some h := header ▸ mem
  have facts : ∀ s ∈ (a.outputs.map TlsStage.view).filter (Mir.chosen false),
      low ≤ s.addr ∧ s.addr + s.size ≤ top + over ∧ (∃ n, s.align = 2^n) ∧ s.align ≤ most := by
    intro s m
    obtain ⟨m,yes⟩ := List.mem_filter.mp m
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
    obtain ⟨flag,size⟩ := (selection false _).1.mp yes
    have size : o.size.val ≠ 0 := size.resolve_right fun x => by simp at x
    have flag : o.flags.val.testBit 10 := by
      have flag : o.flags.val &&& 1024 ≠ 0 := flag
      rw [show 1024 = 2^10 from rfl,Nat.and_two_pow] at flag
      cases e : o.flags.val.testBit 10 with
      | true => rfl
      | false => rw [e] at flag; exact absurd rfl flag
    obtain ⟨on,pow,le⟩ := threads o mo flag size
    obtain ⟨lo,hi⟩ := held.threads o mo on
    exact ⟨lo,hi,pow,le⟩
  obtain ⟨x,B,rfl,-,-,end_⟩ := envelope out
  obtain ⟨pre,s,post,e,first,-⟩ := B.first
  have start := (facts s (by rw [e]; simp)).1
  obtain ⟨last,-,al⟩ := B.tight (top + over) x.memEnd most some_ fun s m => ⟨(facts s m).2.1,(facts s m).2.2.2,fun _ => (B.ranges s m).2.1⟩
  have pow : ∃ n, (Mir.finish x).align = 2^n := by
    unfold Mir.layout at out
    split at out
    · cases out
    · rename_i s ss e
      rw [← Option.some.inj out]
      exact power (s::ss) _ ⟨0,rfl⟩ fun y m => (facts y (by rw [e]; exact m)).2.2.1
  obtain ⟨n,pow⟩ := pow
  have al : (Mir.finish x).align ≤ most := al
  have width : (Mir.finish x).vaddr + (Mir.finish x).memsz + ((Mir.finish x).align - 1) < Mir.limit := by rw [end_]; omega
  have hi := (placement _ pow width).2.1
  rw [end_] at hi
  refine ⟨by show low ≤ x.vaddr; omega,by omega⟩

/-- The window of `compact`, from what the layout says and where the parts are. -/
theorem window {low top over most : Nat} (held : LayoutStage.Held low top over a) (ps : List Part)
    (parts : ∀ p ∈ ps, ∀ o, a.outputs[(g.place p.block.id).1]? = some o → o.flags.val.testBit 1)
    (header : a.block = Relr.Dynamic.TlsLayout.Mir.layout false (a.outputs.map TlsStage.view))
    (threads : ∀ o ∈ a.outputs, o.flags.val.testBit 10 → o.size.val ≠ 0 →
      o.flags.val.testBit 1 ∧ (∃ n, o.align.val = 2^n) ∧ o.align.val ≤ most)
    (some_ : 1 ≤ most) (small : top + over + most < Relr.Dynamic.TlsLayout.Mir.limit) : Window a g ps low (top + over + most) :=
  ⟨fun p m o f => by have := held.threads o (List.mem_of_getElem? f) (parts p m o f); omega,
    fun h m => by have := held.loads h m; omega,fun _ m => block held header threads some_ small m⟩

/-- What the header of a lazy GOT can need. -/
def lazily (page : Nat) (T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits) (s : LoadStage.Step.Section) : Nat :=
  if (T s).lazy = true then page + s.align.val else 0

/-- What the sections cost is within twice their sizes and alignments. `.tbss` pays for its alignment once more. -/
theorem costs (rules : bald_layout_builtin_step.plain.Rules) (T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits) (ss : List LoadStage.Step.Section) :
    (ss.map (LoadCosts.needs rules T)).sum + (ss.map LoadCosts.hang).sum ≤
      (ss.map (·.size.val)).sum + 2 * (ss.map (·.align.val)).sum + (ss.map (lazily rules.pages.relro.val T)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons]
    have one : LoadCosts.needs rules T s + LoadCosts.hang s ≤ s.size.val + 2 * s.align.val + lazily rules.pages.relro.val T s := by
      unfold LoadCosts.needs LoadCosts.hang lazily
      split <;> split <;> omega
    omega

/-- The bound `sparing` of `compact`. The output sections come from the parts `ps` of the program and from tables of `extra`
bytes: `sizes` pays for the padding between parts, and `aligns` says that each output section has the alignment of a part. -/
theorem sparing (rules : bald_layout_builtin_step.plain.Rules) (T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits)
    {ss : List LoadStage.Step.Section} {j : LinkObjects.Job} {low base top headers word most extra : Nat}
    (reach : top ≤ base + headers + 20 * (rules.pages.load.val + rules.pages.relro.val) +
      ((ss.map (LoadCosts.needs rules T)).sum + word + rules.pages.relro.val))
    (close : base < low + rules.pages.load.val)
    (sizes : (ss.map (·.size.val)).sum ≤ (j.parts.map fun p => 2 * p.size + max 1 p.alignment).sum + extra)
    (aligns : (ss.map (·.align.val)).sum ≤ (j.parts.map fun p => max 1 p.alignment).sum + extra)
    (largest : most ≤ (j.parts.map fun p => max 1 p.alignment).sum + extra)
    (tables : headers + rules.pages.load.val + 20 * (rules.pages.load.val + rules.pages.relro.val) + 2 * word + rules.pages.relro.val +
      (ss.map (lazily rules.pages.relro.val T)).sum + 4 * extra ≤ 2^20) :
    top + ((ss.map LoadCosts.hang).sum + word) + most ≤ low + Equivalence.room j := by
  have cost := costs rules T ss
  have split_ : ∀ ps : List Part, 2 * (ps.map fun p => p.size + 2 * max 1 p.alignment).sum =
      (ps.map fun p => 2 * p.size + max 1 p.alignment).sum + 3 * (ps.map fun p => max 1 p.alignment).sum := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons]; omega
  have := split_ j.parts
  unfold Equivalence.room
  omega

/-- Packed inputs take their rooms, and less than its alignment before each. -/
theorem packed_end : ∀ (n : Nat) (xs : List RunPacking.Item), (∀ x ∈ xs, 0 < x.align) →
    (RunPacking.pack n xs).2 ≤ n + (xs.map fun x => x.room + x.align).sum := by
  intro n xs
  induction xs generalizing n with
  | nil => intro _; simp [RunPacking.pack]
  | cons x xs ih =>
    intro pos
    have here := pos x List.mem_cons_self
    have next := ih (RunPacking.up x.align n + x.room) fun y m => pos y (List.mem_cons_of_mem _ m)
    have near := (RunPacking.up_spec here n).2.2
    simp only [RunPacking.pack,List.map_cons,List.sum_cons] at next ⊢
    omega

/-- What an output section holds: some parts, and tables that Bald makes. -/
structure Holds (s : LoadStage.Step.Section) (ps : List Part) (table : Nat) : Prop where
  size : s.size.val ≤ (RunPacking.pack 0 (ps.map fun p => ⟨max 1 p.alignment,p.size⟩)).2 + table
  /-- The section has the largest alignment of its parts, or that of its table. -/
  align : (∃ p ∈ ps, s.align.val ≤ max 1 p.alignment) ∨ s.align.val ≤ table

private theorem one_of {f : Part → Nat} {p : Part} : ∀ {ps : List Part}, p ∈ ps → f p ≤ (ps.map f).sum := by
  intro ps
  induction ps with
  | nil => intro h; cases h
  | cons q ps ih =>
    intro h
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

/-- **The assumptions `sizes` and `aligns` of `sparing`**, if each part lies in one output section. -/
theorem sums {ss : List LoadStage.Step.Section} {held : List (List Part × Nat)} {ps : List Part}
    (each : List.Forall₂ (fun s h => Holds s h.1 h.2) ss held) (once : List.Subperm (held.flatMap (·.1)) ps) :
    (ss.map (·.size.val)).sum ≤ (ps.map fun p => 2 * p.size + max 1 p.alignment).sum + (held.map (·.2)).sum ∧
    (ss.map (·.align.val)).sum ≤ (ps.map fun p => max 1 p.alignment).sum + (held.map (·.2)).sum := by
  have both : (ss.map (·.size.val)).sum ≤ ((held.flatMap (·.1)).map fun p => 2 * p.size + max 1 p.alignment).sum + (held.map (·.2)).sum ∧
      (ss.map (·.align.val)).sum ≤ ((held.flatMap (·.1)).map fun p => max 1 p.alignment).sum + (held.map (·.2)).sum := by
    clear once
    induction each with
    | nil => simp
    | @cons s h ss held one _ ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      have fits := packed_end 0 (h.1.map fun p => ⟨max 1 p.alignment,p.size⟩) fun x m => by
        obtain ⟨p,-,rfl⟩ := List.mem_map.mp m
        show 0 < max 1 p.alignment
        omega
      rw [List.map_map] at fits
      have twice : ∀ l : List Part, (l.map ((fun x : RunPacking.Item => x.room + x.align) ∘ fun p => ⟨max 1 p.alignment,p.size⟩)).sum ≤
          (l.map fun p => 2 * p.size + max 1 p.alignment).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih => simp only [List.map_cons,List.sum_cons,Function.comp] at ih ⊢; omega
      have := twice h.1
      have := one.size
      have wide : s.align.val ≤ (h.1.map fun p => max 1 p.alignment).sum + h.2 := by
        rcases one.align with ⟨p,m,le⟩|le
        · have := one_of (f := fun p => max 1 p.alignment) m; omega
        · omega
      omega
  obtain ⟨l,same,sub⟩ := once
  have less (f : Part → Nat) : ((held.flatMap (·.1)).map f).sum ≤ (ps.map f).sum := by
    rw [← (same.map f).sum_eq]
    exact (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _
  have a := less fun p => 2 * p.size + max 1 p.alignment
  have b := less fun p => max 1 p.alignment
  omega

#print axioms sums
#print axioms compact
#print axioms sparing
#print axioms window
end WindowStage

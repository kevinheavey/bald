import CliScanRefines
import CliControlHeads

/-! Relate the iterator used by the driver's fast control scan to the
same groups as the parser. Only heads are passed to the filter. -/
open Aeneas Aeneas.Std Result CliDriver.Extracted bald_driver_options
open Aeneas.Std.core.iter.traits.iterator
namespace CliControl

variable {σ : Type} [scan.Arity σ]

def Counts (word : String → Str) (ws : List String) (d : Driver)
    (width : CliGroups.Arity) : Prop :=
  ∀ x ∈ ws, ∀ y : Option String, (∀ t ∈ y, t ∈ ws) →
    ∃ n : Std.Usize, scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = width x y

theorem Counts.restrict {word : String → Str} {ws vs : List String} {d : Driver}
    {width : CliGroups.Arity} (ok : Counts word ws d width) (sub : vs ⊆ ws) :
    Counts word vs d width :=
  fun x mem y next => ok x (sub mem) y (fun _ h => sub (next _ h))

abbrev Groups := core.iter.traits.iterator.Iterator scan.Options (Str × Slice Str)

theorem cursor (it : Groups) (reads : it.next = advance) (word : String → Str)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--") (width : CliGroups.Arity)
    (ws : List String) (s : scan.Options) (counts : Counts word ws s.driver width)
    (args : s.args.val.drop s.at.val = ws.map word) :
    ∃ gs, it.Yields s gs ∧ gs.map Prod.fst =
      (CliGroups.split width ws).options.map (fun g => word g.head) := by
  induction ws using CliGroups.split.induct width generalizing s with
  | case1 =>
    rw [CliGroups.split]
    exact ⟨[], .nil (t := s) (reads ▸ exhausted s args), rfl⟩
  | case2 xs =>
    rw [List.map_cons, (sep "--").mpr rfl] at args
    rw [CliGroups.stop]
    refine ⟨[], .nil (t := {s with «at» := Slice.len s.args}) ?_, rfl⟩
    rw [reads, stop s _ args]
  | case3 x xs head n ih =>
    obtain ⟨k, count, size⟩ := counts x (by simp) xs.head? (by
      intro y mem
      cases xs <;> simp_all)
    rw [← List.head?_map] at count
    rw [List.map_cons] at args
    obtain ⟨values, i, reading, _, _, rest⟩ := owned s _ _ k args (mt (sep x).mp head) count
    rw [size, ← List.map_drop] at rest
    obtain ⟨gs, trace, names⟩ := ih {s with «at» := i}
      (counts.restrict (fun _ mem => List.mem_cons_of_mem _ (List.mem_of_mem_drop mem))) rest
    refine ⟨(word x, values) :: gs, .cons ?_ trace, ?_⟩
    · rw [reads, reading]
    · rw [CliGroups.split, ite_eq_right head, List.map_cons, names]
      rfl

def keep (key : Str → Bool) (g : Str × Slice Str) :=
  if key g.1 then some g.1 else none

/-- Record the input trace as well as the visible words. Rust can consume
the adapter through either its next method or its specialized fold. -/
def Filtered {F : Type} (it : Groups)
    (fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str))
    (fm : core.iter.adapters.filter_map.FilterMap scan.Options F) (ws : List Str) : Prop :=
  ∃ gs select, it.Yields fm.inner gs ∧
    (∀ g ∈ gs, fn.call_mut fm.f g = ok (select g, fm.f)) ∧ gs.filterMap select = ws

theorem Filtered.yields {F : Type} {it : Groups}
    {fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str)}
    {fm : core.iter.adapters.filter_map.FilterMap scan.Options F} {ws : List Str}
    (h : Filtered it fn fm ws) : (IteratorFilterMap it fn).Yields fm ws := by
  obtain ⟨gs, select, trace, call, rfl⟩ := h
  exact trace.filterMap fn fm.f select call

theorem filtered {F : Type} (it : Groups) (reads : it.next = advance)
    (fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str)) (f : F)
    (key : Str → Bool)
    (word : String → Str) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (width : CliGroups.Arity) (ws : List String) (s : scan.Options)
    (counts : Counts word ws s.driver width) (args : s.args.val.drop s.at.val = ws.map word)
    (test : ∀ g : Str × Slice Str, g.1 ∈ ws.map word → fn.call_mut f g = ok (keep key g, f)) :
    Filtered it fn ⟨s, f⟩ ((heads width (key ∘ word) ws).map word) := by
  obtain ⟨gs, trace, names⟩ := cursor it reads word sep width ws s counts args
  have run : ∀ g ∈ gs, fn.call_mut f g = ok (keep key g, f) := by
    intro g h
    apply test
    have mem := List.mem_map_of_mem (f := Prod.fst) h
    rw [names] at mem
    obtain ⟨w, present, eq⟩ := List.mem_map.mp mem
    refine List.mem_map.mpr ⟨w.head, ?_, eq⟩
    rw [← CliGroups.partition width ws]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, present, by simp⟩)
  refine ⟨gs, keep key, trace, run, ?_⟩
  have identity : gs.filterMap (keep key) = (gs.map Prod.fst).filter key := by
    clear trace names run
    induction gs with
    | nil => rfl
    | cons g gs ih => cases h : key g.1 <;> simp [keep, h, ih]
  rw [identity, names]
  simp only [heads, List.map_map, List.filter_map, Function.comp_def]

end CliControl

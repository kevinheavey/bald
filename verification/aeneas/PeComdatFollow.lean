import PeComdatSelect
import EachMut
import ParLaws

/-! What selection leaves of an object (`resolve_comdat_associations`): sections that go with another one are kept if that one is. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop bald_pe_comdat_select
namespace PeComdatRust
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Roles := Slice (Option bald_pe_comdat.Comdat)
abbrev Object := bald_coff.CoffObject

/-- The section that this one goes with. -/
def parentOf : Option (Option bald_pe_comdat.Comdat) → Option Nat
  | some (some (.Associative p)) => some (UScalar.val (ty := .U32) p)
  | _ => none
def up (roles : Roles) (i : Nat) : Option Nat := parentOf roles.val[i]?

/-- A chain of sections, each going with the next one, ends at `t`, which goes with none. -/
inductive Root (up : Nat → Option Nat) : Nat → Nat → Prop
  | here {s : Nat} (last : up s = none) : Root up s s
  | up {s p t : Nat} (goes : up s = some p) (rest : Root up p t) : Root up s t

theorem Root.same {up : Nat → Option Nat} {s t : Nat} (h : Root up s t) (last : up s = none) : t = s := by
  cases h with
  | here => rfl
  | up goes => rw [last] at goes; cases goes

/-- Whether the section has what the end of its chain has in `first`. -/
def Right (up : Nat → Option Nat) (first kept : List Bool) (i : Nat) : Prop := ∃ t, Root up i t ∧ kept[i]? = first[t]?

theorem written {T : Type} {l l' : List T} {i : Nat} {x : T} (set : l' = l.set i x) (inside : i < l.length) (j : Nat) :
    l'[j]? = if j = i then some x else l[j]? := by
  rw [set, List.getElem?_set]
  by_cases e : i = j
  · subst e; simp [inside]
  · simp [e, Ne.symm e]

theorem updated {T : Type} {s : Slice T} {i : Std.Usize} {x : T} : Gives (Slice.update s i x) fun r => r.val = s.val.set i.val x ∧ i.val < s.val.length := by
  intro r ran
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · rename_i y there
    have := ok_injective ran
    subst this
    exact ⟨by simp, (List.getElem?_eq_some_iff.mp there).1⟩

theorem found {T : Type} {s : Slice T} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y there
    exact there.trans (congrArg some (ok_injective ran))

theorem next_ok {r : core.ops.range.Range Std.Usize} : Gives (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) fun x =>
    x.1 = none ∧ r.end.val ≤ r.start.val ∨ x.1 = some r.start ∧ x.2.end = r.end ∧ x.2.start.val = r.start.val + 1 := by
  intro x ran
  by_cases lt : r.start.val < r.end.val
  · obtain ⟨⟨a, b⟩, run, rfl, v, e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec r lt)
    cases ok_injective (run.symm.trans ran)
    exact .inr ⟨rfl, e, v⟩
  · have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (none, r) := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, lt]
    cases ok_injective (stop.symm.trans ran)
    exact .inl ⟨rfl, by omega⟩

theorem index_ok {p : bald_pe_write_types.InputSectionId} : Gives (bald_pe_write_types.InputSectionId.index p) fun i => i.val = UScalar.val (ty := .U32) p := by
  intro i run
  rw [← ok_injective run]
  exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp_all)

/-! ## One chain -/

abbrev Climb := alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.U8 × Std.Usize

/-- The state of the climb from `s`: what it passed is marked 1 and goes where the current section goes. -/
structure Climbs (roles : Roles) (s : Nat) (old : List Std.U8) (chain : List Std.Usize) (state : List Std.U8) (current : Nat) : Prop where
  from_ : (∃ c ∈ chain, c.val = s) ∨ current = s
  same : ∀ t, Root (up roles) current t → ∀ c ∈ chain, Root (up roles) c.val t
  marks : ∀ i : Nat, state[i]? = some 2#u8 → old[i]? = some 2#u8

/-- **The climb** ends at a section whose end is known, or at one that goes with none. -/
theorem climb_ok {roles : Roles} {chain : alloc.vec.Vec Std.Usize} {state : alloc.vec.Vec Std.U8} {s : Std.Usize} (empty : chain.val = []) :
    Gives (resolve_comdat_associations_loop1_loop0 roles chain state s) fun r => r.2.2.2 = false →
      Climbs roles s.val state.val r.1.val r.2.1.val r.2.2.1.val ∧ (state.val[r.2.2.1.val]? = some 2#u8 ∨ up roles r.2.2.1.val = none) := by
  unfold resolve_comdat_associations_loop1_loop0
  refine Gives.loops (fun x : Climb => Climbs roles s.val state.val x.1.val x.2.1.val x.2.2.val) ?_ ⟨.inr rfl, by simp [empty], fun _ h => h⟩
  rintro ⟨chain, now, current⟩ inv
  dsimp only at inv ⊢
  unfold resolve_comdat_associations_loop1_loop0.body
  refine Gives.step fun i mark => ?_
  have mark := got _ mark
  by_cases two : i = 2#u8
  · subst two
    exact Gives.ret fun _ => ⟨inv, .inl (inv.marks _ mark)⟩
  rw [ite_eq_left (by simpa using two)]
  by_cases one : i = 1#u8
  · rw [ite_eq_left one]
    exact Gives.ret fun h => by cases h
  rw [ite_eq_right one]
  refine Gives.step fun ⟨old, back⟩ changed => ?_
  obtain ⟨there, puts⟩ := got_mut _ changed
  refine Gives.step fun chain1 push => ?_
  have push := pushed _ push
  refine Gives.step fun role look => ?_
  have look := found _ look
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have marks : ∀ i : Nat, (back 1#u8).val[i]? = some 2#u8 → state.val[i]? = some 2#u8 := fun i h => by
    rw [written (puts 1#u8) inside] at h
    split at h
    · simp at h
    · exact inv.marks i h
  have started : ∃ c ∈ chain1.val, c.val = s.val := by
    rw [push]
    rcases inv.from_ with ⟨c, mem, e⟩ | e
    · exact ⟨c, List.mem_append_left _ mem, e⟩
    · exact ⟨current, by simp, e⟩
  have ends (none_ : up roles current.val = none) : Climbs roles s.val state.val chain1.val (back 1#u8).val current.val :=
    ⟨.inl started, fun t root c mem => by
      rw [push] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact inv.same t root c mem
      · cases List.mem_singleton.mp mem; exact root, marks⟩
  have last (h : ∀ p, role ≠ some (.Associative p)) : up roles current.val = none := by
    unfold up; rw [look]
    match role with
    | none => rfl
    | some c => cases c <;> first | rfl | exact absurd rfl (h _)
  match role with
  | none => exact Gives.ret fun _ => ⟨ends (last (by simp)), .inr (last (by simp))⟩
  | some c =>
    cases c with
    | Associative p =>
      refine Gives.step fun p' index => Gives.ret ?_
      have e : p'.val = UScalar.val (ty := .U32) p := index_ok _ index
      have goes : up roles current.val = some p'.val := by unfold up; rw [look, e]; rfl
      exact ⟨.inl started, fun t root c mem => by
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact inv.same t (.up goes root) c mem
        · cases List.mem_singleton.mp mem; exact .up goes root, marks⟩
    | _ => exact Gives.ret fun _ => ⟨ends (last (by simp)), .inr (last (by simp))⟩

/-- **All sections of the chain** get the same. -/
theorem drained_ok {chain : List Std.Usize} {kept : Slice Bool} {state : alloc.vec.Vec Std.U8} {keep : Bool} :
    Gives (resolve_comdat_associations_loop1_loop1 chain kept state keep) fun r =>
      (∀ j : Nat, r.1.val[j]? = kept.val[j]? ∧ (∀ c ∈ chain, c.val ≠ j) ∨ r.1.val[j]? = some keep ∧ ∃ c ∈ chain, c.val = j) ∧
      ∀ j : Nat, r.2.val[j]? = state.val[j]? ∨ ∃ c ∈ chain, c.val = j := by
  unfold resolve_comdat_associations_loop1_loop1
  refine Gives.loops (fun x : alloc.vec.drain.Drain Std.Usize alloc.alloc.Global × Slice Bool × alloc.vec.Vec Std.U8 => ∃ before, chain = before ++ (x.1 : List Std.Usize) ∧
    (∀ j : Nat, x.2.1.val[j]? = kept.val[j]? ∧ (∀ c ∈ before, c.val ≠ j) ∨ x.2.1.val[j]? = some keep ∧ ∃ c ∈ before, c.val = j) ∧
      ∀ j : Nat, x.2.2.val[j]? = state.val[j]? ∨ ∃ c ∈ before, c.val = j) ?_ ⟨[], rfl, fun j => .inl ⟨rfl, by simp⟩, fun j => .inl rfl⟩
  rintro ⟨rest, now, marks⟩ ⟨before, whole, inv, old⟩
  dsimp only at whole inv old
  unfold resolve_comdat_associations_loop1_loop1.body
  refine Gives.step fun ⟨o, rest'⟩ next => ?_
  cases ok_injective next
  match rest with
  | [] =>
    rw [List.append_nil] at whole
    subst whole
    exact Gives.ret ⟨inv, old⟩
  | c :: rest =>
    dsimp only [List.head?_cons, List.tail_cons]
    refine Gives.step fun now' set => ?_
    obtain ⟨set, inside⟩ := updated _ set
    refine Gives.step fun ⟨was, back⟩ changed => ?_
    obtain ⟨there, puts⟩ := got_mut _ changed
    refine Gives.ret ⟨before ++ [c], by rw [whole, List.append_assoc]; rfl, fun j => ?_, fun j => ?_⟩
    · rw [written set inside]
      by_cases e : j = c.val
      · exact .inr ⟨ite_eq_left e, c, by simp, e.symm⟩
      · rw [ite_eq_right e]
        rcases inv j with ⟨a, b⟩ | ⟨a, c', mem, b⟩
        · exact .inl ⟨a, fun c' mem => by
            rcases List.mem_append.mp mem with mem | mem
            · exact b c' mem
            · cases List.mem_singleton.mp mem; exact Ne.symm e⟩
        · exact .inr ⟨a, c', List.mem_append_left _ mem, b⟩
    · dsimp only
      rw [written (puts 2#u8) (List.getElem?_eq_some_iff.mp there).1]
      by_cases e : j = c.val
      · exact .inr ⟨c, by simp, e.symm⟩
      · rw [ite_eq_right e]
        rcases old j with a | ⟨c', mem, b⟩
        · exact .inl a
        · exact .inr ⟨c', List.mem_append_left _ mem, b⟩

/-! ## All sections -/

/-- What holds before section `n`: sections that go with none, those before `n` and those whose mark is 2 have what they should have. -/
structure Sound (roles : Roles) (first : List Bool) (n : Nat) (kept : List Bool) (marks : Option (alloc.vec.Vec Std.U8)) : Prop where
  alone : ∀ i, up roles i = none → Right (up roles) first kept i
  before : ∀ i < n, Right (up roles) first kept i
  marked : ∀ state, marks = some state → ∀ i : Nat, state.val[i]? = some 2#u8 → Right (up roles) first kept i

abbrev Steps := core.ops.range.Range Std.Usize × Slice Bool × Option (alloc.vec.Vec Std.U8) × alloc.vec.Vec Std.Usize

theorem all_ok {text : String} {roles : Roles} {kept : Slice Bool} {n : Std.Usize} {none_ : alloc.vec.Vec Std.Usize} (empty : none_.val = []) :
    Gives (resolve_comdat_associations_loop1 ⟨0#usize, n⟩ text roles kept none none_) fun r => r.1 = .Ok () →
      ∀ i < n.val, Right (up roles) kept.val r.2.val i := by
  unfold resolve_comdat_associations_loop1
  refine Gives.loops (fun x : Steps => x.1.end = n ∧ x.2.2.2.val = [] ∧ Sound roles kept.val x.1.start.val x.2.1.val x.2.2.1) ?_
    ⟨rfl, empty, fun i h => ⟨i, .here h, rfl⟩, fun i h => absurd h (by simp), by simp⟩
  rintro ⟨it, now, marks, chain⟩ ⟨rfl, empty, inv⟩
  dsimp only at empty inv ⊢
  unfold resolve_comdat_associations_loop1.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  rcases next_ok _ next with ⟨rfl, past⟩ | ⟨rfl, same, more⟩
  · exact Gives.ret fun _ i lt => inv.before i (by omega)
  dsimp only at same more ⊢
  refine Gives.step fun role look => ?_
  have look := found _ look
  -- A section that goes with none is as it was.
  have stays (none_ : up roles it.start.val = none) : it'.end = it.end ∧ chain.val = [] ∧ Sound roles kept.val it'.start.val now.val marks :=
    ⟨same, empty, inv.alone, fun i lt => by
      by_cases e : i = it.start.val
      · exact inv.alone i (e ▸ none_)
      · exact inv.before i (by omega), inv.marked⟩
  match role with
  | none => exact Gives.ret (stays (by unfold up; rw [look]; rfl))
  | some c =>
    cases c with
    | Associative p =>
      refine Gives.step fun p' index => ?_
      have e : p'.val = UScalar.val (ty := .U32) p := index_ok _ index
      have goes : up roles it.start.val = some p'.val := by unfold up; rw [look, e]; rfl
      refine Gives.step fun role' look' => ?_
      have look' := found _ look'
      refine Gives.step fun ⟨it2, b⟩ asks => ?_
      have asks : it2 = it' ∧ (b = false → up roles p'.val = none) := by
        match role' with
        | none => cases ok_injective asks; exact ⟨rfl, fun _ => by unfold up; rw [look']; rfl⟩
        | some c' =>
          cases c' <;> (
            obtain ⟨b1, one, asks⟩ := bound asks
            cases ok_injective one
            cases ok_injective asks
            refine ⟨rfl, fun h => ?_⟩
            first | (cases h; done) | (unfold up; rw [look']; rfl))
      obtain ⟨rfl, alone⟩ := asks
      cases b with
      | false =>
        simp only [uncurry, Bool.false_eq_true, ite_false]
        refine Gives.step fun value read => ?_
        have read := found _ read
        refine Gives.step fun now' set => Gives.ret ?_
        obtain ⟨set, inside⟩ := updated _ set
        obtain ⟨t, root, is⟩ := inv.alone _ (alone rfl)
        have right (i : Nat) (old : i ≠ it.start.val → Right (up roles) kept.val now.val i) : Right (up roles) kept.val now'.val i := by
          by_cases h : i = it.start.val
          · subst h; exact ⟨t, .up goes root, by rw [written set inside, ite_eq_left rfl, ← is, read]⟩
          · obtain ⟨t', root', is'⟩ := old h
            exact ⟨t', root', by rw [written set inside, ite_eq_right h, is']⟩
        exact ⟨same, empty, fun i h => right i fun _ => inv.alone i h, fun i lt => right i fun h => inv.before i (by have : i < it2.start.val := lt; omega),
          fun state h i two => right i fun _ => inv.marked state h i two⟩
      | true =>
        simp only [uncurry, ite_true]
        refine Gives.step fun ⟨state, back⟩ got_ => ?_
        have known : (∀ i : Nat, state.val[i]? = some 2#u8 → Right (up roles) kept.val now.val i) ∧ back = some := by
          unfold core.option.Option.get_or_insert_with at got_
          match marks with
          | some old => cases ok_injective got_; exact ⟨inv.marked _ rfl, rfl⟩
          | none =>
            obtain ⟨zeros, make, got_⟩ := bound got_
            cases ok_injective got_
            refine ⟨fun i two => ?_, rfl⟩
            obtain ⟨v, run, zeros, -⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 (Slice.len roles) rfl)
            cases ok_injective (run.symm.trans make)
            rw [zeros, List.getElem?_replicate] at two
            split at two <;> simp at two
        obtain ⟨known, rfl⟩ := known
        refine Gives.step fun ⟨chain1, state1, current, cycle⟩ climb => ?_
        have climb := climb_ok empty _ climb
        cases cycle with
        | true =>
          simp only [uncurry, ite_true]
          iterate 7 refine Gives.step fun _ _ => ?_
          exact Gives.ret fun h => by cases h
        | false =>
          simp only [uncurry, Bool.false_eq_true, ite_false]
          obtain ⟨climbs, last⟩ := climb rfl
          dsimp only at climbs last
          refine Gives.step fun keep read => ?_
          have read := found _ read
          obtain ⟨t, root, is⟩ : Right (up roles) kept.val now.val current.val := last.elim (known _) (inv.alone _)
          refine Gives.step fun ⟨rest, left⟩ drain => ?_
          have drain : rest = chain1.val ∧ left.val = [] := by
            unfold alloc.vec.Vec.drain at drain
            obtain ⟨first, starts, drain⟩ := bound drain
            cases ok_injective starts
            obtain ⟨last, ends, drain⟩ := bound drain
            cases ok_injective ends
            simp only [List.take_zero, List.drop_length, List.append_nil, Nat.zero_le, le_refl, and_self, ite_true, List.take_length, List.drop_zero] at drain
            obtain ⟨v, made, drain⟩ := bound drain
            cases ok_injective drain
            exact ⟨rfl, ParLaws.vec_val made⟩
          obtain ⟨rfl, left_⟩ := drain
          refine Gives.step fun ⟨now', state2⟩ fills => Gives.ret ?_
          obtain ⟨fills, marks'⟩ := drained_ok _ fills
          dsimp only at fills marks' ⊢
          have right (i : Nat) (old : (∀ c ∈ chain1.val, c.val ≠ i) → Right (up roles) kept.val now.val i) : Right (up roles) kept.val now'.val i := by
            rcases fills i with ⟨a, b⟩ | ⟨a, c, mem, rfl⟩
            · obtain ⟨t', root', is'⟩ := old b
              exact ⟨t', root', by rw [a, is']⟩
            · exact ⟨t, climbs.same t root c mem, by rw [a, ← is, read]⟩
          have own : Right (up roles) kept.val now'.val it.start.val := by
            rcases climbs.from_ with ⟨c, mem, e⟩ | e
            · exact right _ fun no => absurd e (no c mem)
            · exact right _ fun _ => e ▸ ⟨t, root, is⟩
          refine ⟨same, left_, fun i h => right i fun _ => inv.alone i h, fun i lt => ?_, fun state h i two => ?_⟩
          · by_cases h : i = it.start.val
            · exact h ▸ own
            · exact right i fun _ => inv.before i (by have : i < it2.start.val := lt; omega)
          · cases h
            rcases marks' i with e | ⟨c, mem, e⟩
            · exact right i fun _ => known i (climbs.marks i (e ▸ two))
            · exact right i fun no => absurd e (no c mem)
    | _ => exact Gives.ret (stays (by unfold up; rw [look]; rfl))

/-! ## What is left out before -/

/-- A section that isn't for the image is not kept, unless it is DWARF that GNU `ld` keeps. -/
def Drops (o : Object) (j : Nat) (old new : Bool) : Prop := ∃ (i : Std.Usize) (b : Bool), i.val = j ∧ bald_coff.CoffObject.is_droppable_section o i = ok b ∧
  (b = false ∧ new = old ∨ b = true ∧ ∃ k, bald_coff.CoffObject.is_kept_dwarf o i = ok k ∧ new = (k && old))

abbrev Walk := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut Bool)

/-- Writes to the next element and those behind it go behind `out` in what `back` returns. -/
def Ahead (back : Walk → Walk) (i len : Nat) (out : List Bool) : Prop :=
  ∀ t : Walk, t.iter.slice.val.length = len → (back t).iter.slice.val = out ++ t.iter.slice.val.drop i

theorem next_flag {s : Slice Bool} {i : Nat} {count : Std.Usize} {r} (at_ : count.val = i)
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut Bool) ⟨⟨s, i⟩, count⟩ = ok r) :
    s.val.length ≤ i ∧ r = (none, ⟨⟨s, i⟩, count⟩, fun later _ => later) ∨ ∃ x n, s.val[i]? = some x ∧ n.val = i+1 ∧ r = (some (count, x), ⟨⟨s, i+1⟩, n⟩,
      fun later y => {later with iter := EachMut.put i later.iter (y.map Prod.snd)}) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next_mut at h
  obtain ⟨⟨x, rest, back⟩, next, h⟩ := bound h
  have next : core.slice.iter.IteratorIterMut.next ⟨s, i⟩ = ok (x, rest, back) := next
  rw [EachMut.next_mut] at next
  cases there : s.val[i]? with
  | none =>
    rw [there] at next
    cases ok_injective next
    cases ok_injective h
    exact .inl ⟨List.getElem?_eq_none_iff.mp there, rfl⟩
  | some y =>
    rw [there] at next
    cases ok_injective next
    obtain ⟨n, plus, h⟩ := bound h
    cases ok_injective h
    refine .inr ⟨y, n, rfl, ?_, rfl⟩
    have lt := (List.getElem?_eq_some_iff.mp there).1
    have := s.property
    obtain ⟨z, run, wraps, v⟩ := Straight.plusSize count 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have : z = n := by first | exact ok_injective (run.symm.trans plus) | exact wraps.symm.trans (ok_injective plus)
    rw [← this, v, at_, UScalar.ofNatCore_val_eq]

theorem drops_ok {o : Object} {s : Slice Bool} : Gives (resolve_comdat_associations_loop0 o ⟨⟨s, 0⟩, 0#usize⟩ (fun e => e) o.name o.origin o.header o.sections o.selected_comdats
    o.hotpatch_padding o.lto_generated o.lto_summary o.symbols o.ahead o.symbol_format o.defined_external_count o.string_table_off o.long_section_names o.notes
    o.directive_kinds o.name_ids o.markers o.non_gnu) fun r => (r.2 r.1).iter.slice.val.length = s.val.length ∧
      ∀ (j : Nat) b, s.val[j]? = some b → ∃ b', (r.2 r.1).iter.slice.val[j]? = some b' ∧ Drops o j b b' := by
  unfold resolve_comdat_associations_loop0
  refine Gives.loops (fun x : Walk × (Walk → Walk) => ∃ i, x.1.iter = ⟨s, i⟩ ∧ x.1.count.val = i ∧ ∃ out, out.length = i ∧ i ≤ s.val.length ∧
    (∀ (j : Nat) b, j < i → s.val[j]? = some b → ∃ b', out[j]? = some b' ∧ Drops o j b b') ∧ Ahead x.2 i s.val.length out) ?_
    ⟨0, rfl, rfl, [], rfl, Nat.zero_le _, fun j b h => absurd h (by simp), fun t _ => by simp⟩
  rintro ⟨⟨it, count⟩, back⟩ ⟨i, is, at_, out, len, le, made, returns⟩
  dsimp only at is at_ returns
  subst is
  unfold resolve_comdat_associations_loop0.body
  refine Gives.step fun r next => ?_
  -- Whatever is written here, the rest stays open.
  have further (x x' : Bool) (n : Std.Usize) (there : s.val[i]? = some x) (hn : n.val = i+1) (drops : Drops o i x x') (y : Option (Std.Usize × Bool)) (hy : y.map Prod.snd = some x') :
      ∃ k, (⟨⟨s, i+1⟩, n⟩ : Walk).iter = ⟨s, k⟩ ∧ n.val = k ∧ ∃ out, out.length = k ∧ k ≤ s.val.length ∧
        (∀ (j : Nat) b, j < k → s.val[j]? = some b → ∃ b', out[j]? = some b' ∧ Drops o j b b') ∧
        Ahead (fun e => back {e with iter := EachMut.put i e.iter (y.map Prod.snd)}) k s.val.length out := by
    have lt := (List.getElem?_eq_some_iff.mp there).1
    refine ⟨i+1, rfl, hn, out ++ [x'], by simp [len], lt, fun j b h hb => ?_, fun t e => ?_⟩
    · by_cases last : j = i
      · subst last
        cases there.symm.trans hb
        exact ⟨x', by rw [List.getElem?_append_right (by omega), len]; simp, drops⟩
      · obtain ⟨b', h', d⟩ := made j b (by omega) hb
        exact ⟨b', by rw [List.getElem?_append_left (by omega)]; exact h', d⟩
    · rw [hy]
      have put_ : (EachMut.put i t.iter (some x')).slice.val = t.iter.slice.val.set i x' := by simp [EachMut.put, Slice.setAtNat]
      rw [returns _ (by dsimp only; rw [put_, List.length_set]; exact e)]
      dsimp only
      rw [put_, EachMut.drop_set _ _ _ (e ▸ lt), List.append_assoc]
      rfl
  rcases next_flag at_ next with ⟨past, rfl⟩ | ⟨x, n, there, hn, rfl⟩
  · refine Gives.ret ?_
    dsimp only
    have all : (back ⟨⟨s, i⟩, count⟩).iter.slice.val = out := by
      rw [returns _ rfl]
      simp [List.drop_eq_nil_of_le past]
    rw [all]
    exact ⟨by omega, fun j b h => made j b (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩
  · dsimp only
    refine Gives.step fun b drop => ?_
    have drop : bald_coff.CoffObject.is_droppable_section o count = ok b := drop
    cases b with
    | false => exact Gives.ret (further x x n there hn ⟨count, false, at_, drop, .inl ⟨rfl, rfl⟩⟩ _ rfl)
    | true =>
      refine Gives.step fun k keeps => ?_
      have keeps : bald_coff.CoffObject.is_kept_dwarf o count = ok k := keeps
      cases k with
      | true => exact Gives.ret (further x x n there hn ⟨count, true, at_, drop, .inr ⟨rfl, true, keeps, rfl⟩⟩ _ rfl)
      | false => exact Gives.ret (further x false n there hn ⟨count, true, at_, drop, .inr ⟨rfl, false, keeps, rfl⟩⟩ _ rfl)

/-- **`resolve_comdat_associations`**: a section stays if the one at the end of its chain does, once those are left out that aren't for the image.
Not for ARM64EC. -/
theorem follow_ok {o : Object} {roles : Roles} {kept kept' : Slice Bool} (plain : bald_coff_types.is_arm64ec o.header.machine = ok false)
    (run : resolve_comdat_associations o roles kept = ok (.Ok (), kept')) :
    ∃ first : List Bool, first.length = kept.val.length ∧ (∀ (j : Nat) b, kept.val[j]? = some b → ∃ b', first[j]? = some b' ∧ Drops o j b b') ∧
      ∀ i < roles.val.length, ∃ t, Root (up roles) i t ∧ kept'.val[i]? = first[t]? := by
  unfold resolve_comdat_associations at run
  obtain ⟨⟨im, back1⟩, start, run⟩ := bound run
  obtain ⟨⟨it, back2⟩, number, run⟩ := bound run
  obtain ⟨⟨e, back3⟩, drops, run⟩ := bound run
  obtain ⟨b, machine, run⟩ := bound run
  cases ok_injective (plain.symm.trans machine)
  obtain ⟨kept1, same, run⟩ := bound run
  have all := all_ok rfl _ run rfl
  cases ok_injective same
  cases ok_injective start
  cases ok_injective number
  obtain ⟨len, drops⟩ := drops_ok _ drops
  exact ⟨_, len, drops, all⟩
#print axioms follow_ok

end PeComdatRust

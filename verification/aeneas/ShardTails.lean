import FinishSteps
import ShardPlaces

/-! Ordinary contents that would push the shards of a name past 4 GiB go behind them. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range at_slice slice_mut small_size align_up_exact)
open bald_layout_merge_types (OutputSectionId OutputSection)
open bald_layout_bin_merge_finish.bald_layout_bin_merge_names (MergeNameId)

abbrev Tail := OutputSectionId × Std.U64 × Std.U64

/-- The same sections, but perhaps with other sizes. -/
def Resized (old new : List OutputSection) : Prop :=
  new.length = old.length ∧ ∀ (x : Nat) (s : OutputSection), old[x]? = some s → ∃ size, new[x]? = some {s with size}

/-- These tails are the ordinary contents of sections from `old`, each section at most once and only sections with `P`. -/
structure Tails (P : Nat → Prop) (old : List OutputSection) (l : List Tail) : Prop where
  once : (l.map (·.1.val)).Nodup
  each : ∀ e ∈ l, ∃ s, old[e.1.val]? = some s ∧ e.2 = (s.size,s.align) ∧ P e.1.val

theorem bare {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

private theorem section_made (i : Std.Usize) (small : i.val < 2^32) : Ends (OutputSectionId.from_usize_unchecked i) fun id => id.val = i.val := by
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by rw [small_size]; rfl
  have le : i ≤ UScalar.cast .Usize core.num.U32.MAX := by rw [UScalar.le_equiv,top]; omega
  unfold OutputSectionId.from_usize_unchecked
  simp only [lift,bind_ok,massert,le,ite_true]
  refine Ends.ret ?_
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

theorem place_names_behind {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (names : Slice (Option MergeNameId))
    (sections : Slice OutputSection) (bases : Slice (Array Std.U64 shards)) (small : names.val.length < 2^32) :
    Gives (place_names all names sections bases (alloc.vec.Vec.new Tail)) fun r =>
      Resized sections.val r.2.1.val ∧ Tails (fun x => ∃ id, names.val[x]? = some (some id)) sections.val r.2.2.2.val := by
  unfold place_names place_names_loop
  have len : (Slice.len names).val = names.val.length := by simp
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × Slice OutputSection × Slice (Array Std.U64 shards) × alloc.vec.Vec Tail =>
      x.1.end.val = names.val.length ∧ Resized sections.val x.2.1.val ∧ Tails (fun x => ∃ id, names.val[x]? = some (some id)) sections.val x.2.2.2.val ∧ (∀ e ∈ x.2.2.2.val, e.1.val < x.1.start.val) ∧
      ∀ y, x.1.start.val ≤ y → x.2.1.val[y]? = sections.val[y]?) ?_
    ⟨len,⟨rfl,fun _ s h => ⟨s.size,h⟩⟩,⟨by simp [alloc.vec.Vec.new],fun e me => by simp [alloc.vec.Vec.new] at me⟩,
      fun e me => (by simp [alloc.vec.Vec.new] at me),fun _ _ => rfl⟩
  rintro ⟨range,secs,bs,beh⟩ ⟨stop,sized,tails,low,later⟩
  dsimp only at stop sized tails low later
  unfold place_names_loop.body
  dsimp only [uncurry]
  refine .step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact .ret ⟨sized,tails⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    have skip : range1.end.val = names.val.length ∧ Resized sections.val secs.val ∧ Tails (fun x => ∃ id, names.val[x]? = some (some id)) sections.val beh.val ∧ (∀ e ∈ beh.val, e.1.val < range1.start.val) ∧
        ∀ y, range1.start.val ≤ y → secs.val[y]? = sections.val[y]? :=
      ⟨by rw [same]; exact stop,sized,tails,fun e me => by have := low e me; omega,fun y le => later y (by omega)⟩
    refine .step fun entry entry_ => ?_
    have entry_ := at_slice entry entry_
    cases entry with
    | none => exact .ret skip
    | some id =>
      refine .step fun s s_ => ?_
      have s_ := at_slice s s_
      have was : sections.val[range.start.val]? = some s := by rw [← later _ (Nat.le_refl _)]; exact s_
      simp only [MergeNameId.index,bind_ok]
      refine .step fun regions _ => .step fun p _ => ?_
      cases p with
      | none => exact .ret ⟨sized,tails⟩
      | some p =>
        obtain ⟨b,size_,others⟩ := p
        dsimp only
        refine .step fun r1 r1_ => .step fun r2 r2_ => ?_
        obtain ⟨got2,put2⟩ := slice_mut r2 r2_
        obtain ⟨_,back1⟩ := r1
        obtain ⟨s2,back2⟩ := r2
        dsimp only at got2 put2 ⊢
        rw [s_] at got2
        cases got2
        have room := (List.getElem?_eq_some_iff.mp s_).1
        have sized' : Resized sections.val (back2 {s with size := size_}).val := by
          refine ⟨by rw [put2,List.length_set]; exact sized.1,fun x t at_ => ?_⟩
          by_cases eq : range.start.val = x
          · subst eq
            rw [was] at at_
            cases at_
            exact ⟨size_,by rw [put2,List.getElem?_set_self room]⟩
          · obtain ⟨z,h⟩ := sized.2 x t at_
            exact ⟨z,by rw [put2,List.getElem?_set_ne eq]; exact h⟩
        have later' : ∀ y, range1.start.val ≤ y → (back2 {s with size := size_}).val[y]? = sections.val[y]? := fun y le => by
          rw [put2,List.getElem?_set_ne (by omega)]; exact later y (by omega)
        split
        · refine .step fun i i_ => .step fun t t_ => .step fun beh' put => .ret ?_
          have i_ : i.val = range.start.val := by
            obtain ⟨z,run,is⟩ := section_made range.start (by omega)
            rw [run] at i_
            rw [← returned i_]; exact is
          have t_ := at_slice t t_
          rw [put2,List.getElem?_set_self room] at t_
          cases t_
          have put := pushed beh' put
          refine ⟨by rw [same]; exact stop,sized',⟨?_,?_⟩,?_,later'⟩
          · dsimp only
            rw [put,List.map_append,List.nodup_append]
            refine ⟨tails.once,by simp,fun a ma c mc eq => ?_⟩
            obtain ⟨e,me,rfl⟩ := List.mem_map.mp ma
            simp only [List.map_cons,List.map_nil,List.mem_singleton] at mc
            have := low e me
            omega
          · dsimp only
            intro e me
            rw [put] at me
            rcases List.mem_append.mp me with me | me
            · exact tails.each e me
            · obtain rfl := List.mem_singleton.mp me
              exact ⟨s,by dsimp only; rw [i_]; exact was,rfl,id,by dsimp only; rw [i_]; exact entry_⟩
          · dsimp only
            intro e me
            rw [put] at me
            rcases List.mem_append.mp me with me | me
            · have := low e me; omega
            · obtain rfl := List.mem_singleton.mp me
              dsimp only; omega
        · exact .ret ⟨by rw [same]; exact stop,sized',tails,fun e me => by have := low e me; dsimp only; omega,later'⟩

/-- Sections that have at least the size they had, and are otherwise the same. -/
def Raised (old new : List OutputSection) : Prop :=
  new.length = old.length ∧ ∀ (x : Nat) (s : OutputSection), old[x]? = some s → ∃ size, new[x]? = some {s with size} ∧ s.size.val ≤ size.val

/-- Where the ordinary contents start. -/
theorem start_below {size alignment : Std.U64} (pow : ∃ k, alignment.val = 2^k) (low : size.val < 2^32) :
    Gives (bald_arithmetic.align_up_pow2 size alignment) fun start => size.val ≤ start.val ∧ start.val ≤ 2^63 := by
  intro start up
  obtain ⟨k,eq⟩ := pow
  have top : 2^k ≤ 2^63 := by
    refine Nat.pow_le_pow_right (by decide) ?_
    by_contra no
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 64 ≤ k by omega)
    have := alignment.hBounds
    scalar_tac
  obtain ⟨le,less,whole⟩ := align_up_exact size alignment ⟨k,eq⟩ (by omega) start up
  refine ⟨le,?_⟩
  rcases Nat.lt_or_ge k 63 with lt | ge
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ 62 by omega)
    omega
  · have : 2^k = 2^63 := Nat.le_antisymm top (Nat.pow_le_pow_right (by decide) ge)
    rw [eq,this] at whole less
    omega

theorem append_tail_gives (sections : Slice OutputSection) (placements : Slice (Slice bald_layout_placement.Placement)) (id : OutputSectionId) (size alignment : Std.U64)
    {s : OutputSection} (here : sections.val[id.val]? = some s) (pow : ∃ k, alignment.val = 2^k) (low : s.size.val < 2^32) (few : size.val < 2^63) :
    Gives (bald_layout_section_init.append_tail sections placements id size alignment) fun r => ∃ z, r.1.val = sections.val.set id.val {s with size := z} ∧
      s.size.val + size.val ≤ z.val := by
  unfold bald_layout_section_init.append_tail
  simp only [OutputSectionId.index,lift,bind_ok]
  refine .step fun t t_ => ?_
  have t_ := at_slice t t_
  rw [small_size,here] at t_
  cases t_
  refine .step fun start up => ?_
  obtain ⟨le,fits⟩ := start_below pow low start up
  refine .step fun w _ => ?_
  dsimp only [uncurry]
  refine .step fun back _ => ?_
  have last {z : Std.U64} (sum : PartialLoop.Sum start size z) {places : Slice (Slice bald_layout_placement.Placement)} :
      Gives (do let (t,put) ← Slice.index_mut_usize sections (UScalar.cast .Usize id); ok (put {t with size := z},places))
        fun r => ∃ z, r.1.val = sections.val.set id.val {s with size := z} ∧ s.size.val + size.val ≤ z.val := by
    have sum := sum.val (by omega)
    refine .step fun u u_ => .ret ?_
    obtain ⟨got,put⟩ := slice_mut u u_
    rw [small_size,here] at got
    obtain ⟨t,put_⟩ := u
    cases got
    exact ⟨z,by dsimp only at put ⊢; rw [put,small_size],by omega⟩
  -- Without overflow checks, the sum is no step of its own.
  first
    | exact .step fun z sum => last (.inl sum)
    | exact last (.inr rfl)

/-- The sections with ordinary contents behind their shards grow by them, and the others stay. -/
theorem append_tails_gives (behind : Slice Tail) (sections : Slice OutputSection) (placements : Slice (Slice bald_layout_placement.Placement))
    {P : Nat → Prop} {old : List OutputSection} (tails : Tails P old behind.val) (fine : Aligned old) (few : ∀ s ∈ old, s.size.val < 2^63)
    (low : ∀ e ∈ behind.val, ∀ s, sections.val[e.1.val]? = some s → s.size.val < 2^32) (same : sections.val.length = old.length) :
    Gives (append_tails none behind sections placements) fun r => Raised sections.val r.1.val := by
  unfold append_tails append_tails_loop
  simp only [bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,uncurry]
  refine Gives.loops (fun x : core.slice.iter.Iter Tail × Slice OutputSection × Slice (Slice bald_layout_placement.Placement) =>
      x.1.slice = behind ∧ Raised sections.val x.2.1.val ∧ ∀ (j : Nat) (e : Tail), x.1.i ≤ j → behind.val[j]? = some e → x.2.1.val[e.1.val]? = sections.val[e.1.val]?) ?_
    ⟨rfl,⟨rfl,fun _ s h => ⟨s.size,h,Nat.le_refl _⟩⟩,fun _ _ _ _ => rfl⟩
  rintro ⟨it,now,places⟩ ⟨is,raised,later⟩
  dsimp only at is raised later
  unfold append_tails_loop.body
  dsimp only [uncurry]
  refine .step fun x next => ?_
  obtain ⟨keeps,_,go⟩ := next_element x next
  obtain ⟨o,it1⟩ := x
  dsimp only at keeps go
  cases o with
  | none => exact .ret raised
  | some e =>
    obtain ⟨at_,next_⟩ := go e rfl
    rw [is] at at_ keeps
    obtain ⟨s,was,what,_⟩ := tails.each e (List.mem_of_getElem? at_)
    have mine := later it.i e (Nat.le_refl _) at_
    have inside : e.1.val < sections.val.length := by rw [same]; exact (List.getElem?_eq_some_iff.mp was).1
    have here := List.getElem?_eq_getElem inside
    have low := low e (List.mem_of_getElem? at_) _ here
    have fine := fine s (List.mem_of_getElem? was)
    have few := few s (List.mem_of_getElem? was)
    obtain ⟨id,size,alignment⟩ := e
    cases what
    dsimp only at mine inside here low
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry]
    refine .step fun w ran => .ret ?_
    obtain ⟨z,set_,more⟩ := append_tail_gives _ places id s.size s.align (mine.trans here) fine low few w ran
    obtain ⟨new,places1⟩ := w
    dsimp only at set_
    have set_ : new.val = now.val.set id.val {sections.val[id.val] with size := z} := set_
    refine ⟨keeps,⟨?_,fun x t hx => ?_⟩,fun j e' le at' => ?_⟩
    · show new.val.length = _
      rw [set_,List.length_set]; exact raised.1
    · show ∃ size, new.val[x]? = _ ∧ _
      rw [set_]
      by_cases eq : id.val = x
      · subst eq
        rw [here] at hx
        cases hx
        exact ⟨z,List.getElem?_set_self (by rw [raised.1]; exact inside),by omega⟩
      · rw [List.getElem?_set_ne eq]; exact raised.2 x t hx
    · show new.val[e'.1.val]? = _
      dsimp only at le
      have other : id.val ≠ e'.1.val := fun eq => by
        have a : (behind.val.map (·.1.val))[it.i]? = some id.val := by rw [List.getElem?_map,at_]; rfl
        have b : (behind.val.map (·.1.val))[j]? = some id.val := by rw [List.getElem?_map,at',Option.map_some,eq]
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp a).1 tails.once).mp (a.trans b.symm)
        omega
      rw [set_,List.getElem?_set_ne other]
      exact later j e' (by omega) at'

/-- `place_shards` changes only sizes, and lists the ordinary contents that it did not count. -/
theorem place_shards_behind {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (osec : Slice OutputSectionId) (sections : Slice OutputSection)
    (small : sections.val.length < 2^32) (short : osec.val.length < 2^32) (inside : ∀ o ∈ osec.val, o.val < sections.val.length)
    (apart : ∀ (i j : Nat) (a b : OutputSectionId), osec.val[i]? = some a → osec.val[j]? = some b → a.val = b.val → i = j) :
    Gives (place_shards shards all osec sections (alloc.vec.Vec.new Tail)) fun r => ∀ places, r.1 = .Ok places →
      Resized sections.val r.2.1.val ∧ Tails (fun x => ∃ (i : Nat) (o : OutputSectionId), osec.val[i]? = some o ∧ o.val = x) sections.val r.2.2.val := by
  unfold place_shards
  refine .step fun names made => ?_
  obtain ⟨names',run,len,_,back⟩ := names_ends osec (Slice.len sections) short (by simpa using inside) apart
  rw [run] at made
  obtain rfl := returned made
  refine .step fun _ _ => .step fun _ _ => .step fun w ran => ?_
  have done_ := place_names_behind all _ sections _ (by rw [bare,len]; simpa using small) w ran
  obtain ⟨o,sections1,bases,behind⟩ := w
  dsimp only [uncurry] at done_ ⊢
  cases o with
  | some _ => exact .ret fun _ no => by cases no
  | none =>
    refine .ret fun _ _ => ⟨done_.1,done_.2.once,fun e me => ?_⟩
    obtain ⟨s,h1,h2,id,h3⟩ := done_.2.each e me
    obtain ⟨o,h4,h5⟩ := back _ id (by simpa only [bare] using h3)
    exact ⟨s,h1,h2,_,o,h4,h5⟩

#print axioms place_shards_behind
#print axioms place_names_behind
#print axioms append_tails_gives
end bald_layout_bin_merge_finish

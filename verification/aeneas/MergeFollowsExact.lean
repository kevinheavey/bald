import MergeFollows
import MergeReady

/-! The same for the tables that compare bytes. The model of `hashbrown` gives the entry that the result word names. If the word comes from a
table that gives the first entry that fits, this is the same one. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

abbrev FirstFitTable := List (List Std.U8 × Std.U32)

def fitting (frag : Slice Std.U8) (align : Std.U64) (e : List Std.U8 × Std.U32) : Bool := decide (e.1 = frag.val ∧ e.2.val &&& (align.val - 1) = 0)

/-- The table that gives the first entry that fits. -/
def firstFit : ExactTable FirstFitTable := ⟨fun table _ _ frag align top =>
  match table.find? (fitting frag align) with
  | some e => ok ((UScalar.cast .U64 e.2,false),table)
  | none => do
    let fresh ← bald_arithmetic.align_up_pow2 top align
    ok ((fresh,true),(frag.val,UScalar.cast .U32 fresh) :: table)⟩

theorem ok_same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem cast_back (v : Std.U32) : (UScalar.cast .U32 (UScalar.cast .U64 v : Std.U64) : Std.U32) = v := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq]
  have := v.hBounds
  scalar_tac

/-- With the word that `firstFit` leads to, the model of `hashbrown` gives the same. -/
theorem place_same {own : Slice FragScan} {results : Slice ExactResult} {table : FirstFitTable} {hash : Std.U64} {first : Std.U32} {frag : Slice Std.U8} {align top : Std.U64} {r}
    (ran : firstFit.place table hash first frag align top = ok r) {p : FragScan × ExactResult} (word : (own.val.zip results.val).find? (fun p => p.1.in_off = first) = some p)
    (named : p.2.1.val % 2^32 = (UScalar.cast .U32 r.1.1 : Std.U32).val) : (merge_exact.found own results).place table hash first frag align top = ok r := by
  dsimp only [firstFit] at ran
  dsimp only [merge_exact.found]
  rw [word]
  cases here : table.find? (fitting frag align) with
  | some e =>
    rw [here] at ran
    obtain rfl := (show ((UScalar.cast .U64 e.2,false),table) = r by simpa using ran)
    dsimp only at named
    rw [cast_back] at named
    have fits := List.find?_some here
    split
    · rename_i e' found
      have both := List.find?_some found
      simp only [Bool.and_eq_true,Option.any_some,decide_eq_true_eq] at both
      have : e'.2 = e.2 := UScalar.eq_of_val_eq (both.2.symm.trans named)
      rw [this]
    · rename_i none_
      have := List.find?_eq_none.mp none_ e (List.mem_of_find?_eq_some here)
      simp only [Bool.and_eq_true,Option.any_some,decide_eq_true_eq,not_and] at this
      exact absurd named (this (by simpa [fitting] using fits))
  | none =>
    rw [here] at ran
    have no (e) (me : e ∈ table) : fitting frag align e = false := by simpa using List.find?_eq_none.mp here e me
    split
    · rename_i e' found
      have both := List.find?_some found
      simp only [Bool.and_eq_true] at both
      have := no e' (List.mem_of_find?_eq_some found)
      unfold fitting at this
      rw [this] at both
      cases both.1
    · rw [ite_eq_right (by
        rw [List.any_eq_true]
        rintro ⟨e,me,yes⟩
        have := no e me
        unfold fitting at this
        rw [this] at yes
        cases yes)]
      exact ran

/-- If the first returns, the second returns the same. -/
def Same {α : Type} (m n : Result α) : Prop := ∀ c, m = ok c → n = ok c

theorem Same.refl {α : Type} (m : Result α) : Same m m := fun _ h => h

theorem Same.step {α β : Type} {m : Result α} {f g : α → Result β} (rest : ∀ x, m = ok x → Same (f x) (g x)) : Same (m >>= f) (m >>= g) := by
  intro c ran
  obtain ⟨x,run,ran⟩ := bound ran
  rw [run,bind_tc_ok]
  exact rest x run c ran

/-- Another first step, which has the same value if the rest returns. -/
theorem Same.other {α β : Type} {m n : Result α} {f : α → Result β} (rest : ∀ x c, m = ok x → f x = ok c → n = ok x) : Same (m >>= f) (n >>= f) := by
  intro c ran
  obtain ⟨x,run,ran⟩ := bound ran
  rw [rest x c run ran,bind_tc_ok]
  exact ran

/-- One round of the loop gives the same with both tables. -/
theorem exact_round {S : Type} {sinks : Sink S} {own : Slice FragScan} {results : Slice ExactResult} (distinct : (own.val.map (·.in_off)).Nodup) (long : own.val.length = results.val.length)
    {data : Slice Std.U8} {longs : Slice LongFrag} {align : Std.U64} {iter} (one : iter.fst.slice = own) (two : iter.snd.slice = results) (at_ : iter.fst.i = iter.snd.i)
    {table : FirstFitTable} {top : Std.U64} {sink : S} {last} :
    Same (dedup_exact_loop.body firstFit sinks data longs align iter table top sink last) (dedup_exact_loop.body (merge_exact.found own results) sinks data longs align iter table top sink last) := by
  unfold dedup_exact_loop.body
  refine Same.step fun x next => ?_
  obtain ⟨o,iter1⟩ := x
  have go := next_pair (by rw [one,two]; exact long) at_ _ next
  cases o with
  | none =>
    change Same (ok (done (table,top,sink))) (ok (done (table,top,sink)))
    exact Same.refl _
  | some pair =>
    obtain ⟨scan,slot⟩ := pair
    obtain ⟨h1,h2,_⟩ := go.2 _ rfl
    rw [one] at h1
    rw [two] at h2
    -- The pair that the model looks up is this one.
    have word : (own.val.zip results.val).find? (fun p => p.1.in_off = scan.in_off) = some (scan,slot) := by
      have mine : (own.val.zip results.val)[iter.fst.i]? = some (scan,slot) := List.getElem?_zip_eq_some.mpr ⟨h1,h2⟩
      rw [List.find?_eq_some_iff_getElem]
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp mine
      refine ⟨by simp,iter.fst.i,lt,is,fun j before => ?_⟩
      simp only [List.getElem_zip,Bool.not_eq_true',decide_eq_false_iff_not]
      intro eq
      have inside : iter.fst.i < own.val.length := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.nodup_iff_getElem?_ne_getElem?.mp distinct) j iter.fst.i before (by rw [List.length_map]; exact inside)
      rw [List.getElem?_map,List.getElem?_map,h1,List.getElem?_eq_getElem (by omega)] at this
      exact this (congrArg some eq)
    have same {hash frag align top r} (placed : firstFit.place table hash scan.in_off frag align top = ok r) {out : Std.U32} (out_ : out = UScalar.cast .U32 r.1.1) {owned u}
        (set : ExactResult.set slot out owned = ok u) : (merge_exact.found own results).place table hash scan.in_off frag align top = ok r := by
      refine place_same placed word ?_
      have := set_result slot out owned u set
      have small := out.hBounds
      dsimp only
      rw [this,← out_]
      cases owned <;> simp <;> omega
    refine Same.step fun len _ => ?_
    refine Same.step fun i _ => ?_
    refine Same.step fun s _ => ?_
    refine Same.step fun i1 _ => ?_
    refine Same.step fun frag _ => ?_
    by_cases short : len = 1#u32
    · rw [ite_eq_left short,ite_eq_left short]
      cases last with
      | none =>
        refine Same.other fun r c p1 rest => ?_
        obtain ⟨out,p2,rest⟩ := bound rest
        obtain ⟨_,_,rest⟩ := bound rest
        obtain ⟨_,_,rest⟩ := bound rest
        obtain ⟨u,p3,_⟩ := bound rest
        exact same (r := r) (owned := r.1.2) p1 (Eq.symm (ok_same p2)) p3
      | some p =>
        obtain ⟨byte,known⟩ := p
        refine Same.step fun i2 _ => ?_
        by_cases equal : i2 = byte
        · rw [ite_eq_left equal,ite_eq_left equal]
          exact Same.refl _
        · rw [ite_eq_right equal,ite_eq_right equal]
          refine Same.other fun r c p1 rest => ?_
          obtain ⟨out,p2,rest⟩ := bound rest
          obtain ⟨_,_,rest⟩ := bound rest
          obtain ⟨_,_,rest⟩ := bound rest
          obtain ⟨u,p3,_⟩ := bound rest
          exact same (r := r) (owned := r.1.2) p1 (Eq.symm (ok_same p2)) p3
    · rw [ite_eq_right short,ite_eq_right short]
      refine Same.other fun r c p1 rest => ?_
      obtain ⟨out,p2,rest⟩ := bound rest
      obtain ⟨_,_,rest⟩ := bound rest
      obtain ⟨_,_,rest⟩ := bound rest
      obtain ⟨u,p3,_⟩ := bound rest
      exact same (r := r) (owned := r.1.2) p1 (Eq.symm (ok_same p2)) p3

/-- Each round takes the next pair. -/
theorem exact_moves {T S : Type} {inst : ExactTable T} {sinks : Sink S} {data : Slice Std.U8} {longs : Slice LongFrag} {align : Std.U64} {iter} (same : iter.fst.slice.val.length = iter.snd.slice.val.length)
    (at_ : iter.fst.i = iter.snd.i) {table : T} {top : Std.U64} {sink : S} {last} :
    Gives (dedup_exact_loop.body inst sinks data longs align iter table top sink last) fun r => ∀ y, r = cont y →
      y.1.fst.slice = iter.fst.slice ∧ y.1.snd.slice = iter.snd.slice ∧ y.1.fst.i = iter.fst.i + 1 ∧ y.1.snd.i = iter.fst.i + 1 ∧ iter.fst.i < iter.fst.slice.val.length := by
  unfold dedup_exact_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨o,iter1⟩ := x
  have go := next_pair same at_ _ next
  cases o with
  | none => exact Gives.ret fun y no => by cases no
  | some pair =>
    obtain ⟨scan,slot⟩ := pair
    obtain ⟨h1,_,h3,h4,h5,h6⟩ := go.2 _ rfl
    have last_ (y : core.iter.adapters.zip.Zip (core.slice.iter.Iter FragScan) (core.slice.iter.Iter ExactResult) × T × Std.U64 × S × Option (Std.U8 × Std.U32)) (is : y.1 = iter1) : y.1.fst.slice = iter.fst.slice ∧ y.1.snd.slice = iter.snd.slice ∧ y.1.fst.i = iter.fst.i + 1 ∧ y.1.snd.i = iter.fst.i + 1 ∧
        iter.fst.i < iter.fst.slice.val.length := by rw [is]; exact ⟨h3,h4,h5,h6,(List.getElem?_eq_some_iff.mp h1).1⟩
    refine Gives.step fun len _ => Gives.step fun i _ => Gives.step fun s _ => Gives.step fun i1 _ => Gives.step fun frag _ => ?_
    by_cases short : len = 1#u32
    · rw [ite_eq_left short]
      cases last with
      | none =>
        exact Gives.step fun r _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun y eq => by cases eq; exact last_ _ rfl
      | some p =>
        obtain ⟨byte,known⟩ := p
        refine Gives.step fun i2 _ => ?_
        by_cases equal : i2 = byte
        · rw [ite_eq_left equal]
          exact Gives.step fun _ _ => Gives.ret fun y eq => by cases eq; exact last_ _ rfl
        · rw [ite_eq_right equal]
          exact Gives.step fun r _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun y eq => by cases eq; exact last_ _ rfl
    · rw [ite_eq_right short]
      exact Gives.step fun r _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun y eq => by cases eq; exact last_ _ rfl

/-- Loops whose rounds agree give the same. -/
theorem loops_same {α β : Type} {one two : α → Result (ControlFlow α β)} (inv : α → Prop) (left : α → Nat)
    (step : ∀ x, inv x → Same (one x) (two x) ∧ ∀ y, one x = ok (cont y) → inv y ∧ left y < left x) {x : α} (start : inv x) : Same (loop one x) (loop two x) := by
  generalize size : left x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    subst size
    intro r ran
    obtain ⟨c,run,rest⟩ := round ran
    obtain ⟨same,next⟩ := step x start
    rw [loop.eq_1,same c run]
    cases c with
    | cont y =>
      obtain ⟨h1,h2⟩ := next y run
      simpa using ih _ h2 h1 rfl r rest
    | done y => simpa using rest

theorem exact_same {S : Type} (sinks : Sink S) (check : Bool) {own : Slice FragScan} {longs : Slice LongFrag} (distinct : (own.val.map (·.in_off)).Nodup) (data : Slice Std.U8) (table : FirstFitTable)
    (results : Slice ExactResult) (align top : Std.U64) (sink : S) : Same (dedup_exact check firstFit sinks (own,longs) data table results align top sink)
      (dedup_exact check (merge_exact.found own results) sinks (own,longs) data table results align top sink) := by
  unfold dedup_exact
  refine Same.step fun align1 _ => Same.step fun _ sized => Same.step fun i i_ => Same.step fun iter iter_ => ?_
  have long : own.val.length = results.val.length := by have := same_length _ _ _ sized; simpa using this
  have pair := pair_starts own results
  obtain rfl := (show (⟨own,0⟩ : core.slice.iter.Iter FragScan) = i from ok_same i_)
  rw [pair] at iter_
  obtain rfl := ok_same iter_
  unfold dedup_exact_loop
  refine loops_same (fun x => x.1.fst.slice = own ∧ x.1.snd.slice = results ∧ x.1.fst.i = x.1.snd.i) (fun x => own.val.length - x.1.fst.i) ?_ ⟨rfl,rfl,rfl⟩
  rintro ⟨iter,t,l,s,last⟩ ⟨one,two,at_⟩
  dsimp only at one two at_
  refine ⟨exact_round distinct long one two at_,fun y ran => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := exact_moves (by rw [one,two]; exact long) at_ _ ran y rfl
  rw [one] at h5
  exact ⟨⟨h1.trans one,h2.trans two,h3.trans h4.symm⟩,by dsimp only; omega⟩

/-- The tables of the shard are those of the simple merge, and there is a place for each name. -/
structure SameExact (data : Slice (Slice Std.U8)) (results : Slice ExactResult) (names : Nat) (a : Tables FirstFitTable Unit) (b : ExactMerge) : Prop where
  data_ : b.data = data
  results_ : b.results = results
  long : b.tables.val.length = names
  writes : ∀ w, b.writes = some w → w.val.length = names
  tables : ∀ v t, b.tables.val[v]? = some t → a.table v = t

theorem exact_follows {data : Slice (Slice Std.U8)} {results : Slice ExactResult} {names : Nat} {a : Tables FirstFitTable Unit} {b : ExactMerge} {slot : Std.Usize} {own long}
    {sec start : Std.Usize} {align top : Std.U64} {r} (distinct : (own.val.map (·.in_off)).Nodup) (known : sec.val < data.val.length) (inside : slot.val < names) (rel : SameExact data results names a b)
    (ran : (exactMerge firstFit (⟨fun s _ _ _ => ok s⟩ : Sink Unit) (bytesIn data) results).merge a slot (own,long) sec start align top = ok r) :
    ∃ m, ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge b slot (own,long) sec start align top = ok (r.1,m) ∧ SameExact data results names r.2 m := by
  dsimp only [exactMerge] at ran
  obtain ⟨out,window_,ran⟩ := bound ran
  obtain ⟨⟨t,top1,s⟩,loop_,ran⟩ := bound ran
  obtain rfl := (show (top1,a.put slot.val t s) = r by simpa using ran)
  obtain ⟨s1,h1,h2⟩ := window_slices (len := Slice.len own) (by simpa using window_)
  have loop_ := exact_same _ _ distinct _ _ _ _ _ _ _ loop_
  suffices Ends _ fun x : Std.U64 × ExactMerge => x.1 = top1 ∧ SameExact data results names (a.put slot.val t s) x.2 by
    obtain ⟨⟨top2,m⟩,run,rfl,same⟩ := this
    exact ⟨m,run,same⟩
  obtain ⟨table,back,h3,h4,put⟩ := mut_at (v := b.tables) (i := slot) (by rw [rel.long]; exact inside)
  obtain ⟨bytes,h5⟩ : ∃ bytes, data.val[sec.val]? = some bytes := ⟨_,List.getElem?_eq_getElem known⟩
  have bytes_ : bytesIn data sec.val = bytes := by unfold bytesIn; rw [h5]; rfl
  have table_ := rel.tables _ _ h4
  rw [bytes_,table_] at loop_
  have next (w) (writes : ∀ x, w = some x → x.val.length = names) : SameExact data results names (a.put slot.val t s) { b with tables := back t, writes := w } := by
    refine ⟨rel.data_,rel.results_,by dsimp only; rw [put,List.length_set]; exact rel.long,writes,fun v t' at_ => ?_⟩
    dsimp only at at_
    rw [put,List.getElem?_set] at at_
    simp only [Tables.put]
    split at at_
    · rename_i eq
      split at at_
      · rw [ite_eq_left eq.symm]; exact Option.some.inj at_
      · cases at_
    · rename_i ne
      rw [ite_eq_right (fun e => ne e.symm)]
      exact rel.tables v t' at_
  unfold ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge
  refine Ends.take (by rw [rel.results_]; exact h1) (Ends.take h2 (Ends.take (by rw [rel.data_]; exact slice_at h5) (Ends.take h3 ?_)))
  dsimp only
  cases w : b.writes with
  | none =>
    refine Ends.take (x := (t,none,top1)) (by simp only [merge_exact]; rw [loop_]; simp) ?_
    exact Ends.ret ⟨rfl,next none (by simp)⟩
  | some writes =>
    have size := rel.writes _ w
    obtain ⟨v,back1,h6,_,put1⟩ := mut_at (v := writes) (i := slot) (by rw [size]; exact inside)
    refine Ends.take h6 (Ends.take (x := (t,some v,top1)) (by simp only [merge_exact]; rw [loop_]; simp) ?_)
    exact Ends.ret ⟨rfl,next _ fun x eq => by cases eq; dsimp only; rw [put1,List.length_set]; exact size⟩

theorem first_finds (data : Slice Std.U8) : Finds firstFit data (fun _ _ => True) := by
  refine ⟨fun _ _ _ => trivial,fun t n h start frag align top fresh _ _ up => ?_⟩
  dsimp only [firstFit]
  split
  · exact Ends.ret ⟨trivial,fun no => by cases no⟩
  · exact Ends.take up (Ends.ret ⟨trivial,fun _ => rfl⟩)

theorem quiet_accepts : Accepts (⟨fun s _ _ _ => ok s⟩ : Sink Unit) (fun _ _ => True) :=
  ⟨fun _ _ _ => trivial,fun s n a b c _ => ⟨_,rfl,trivial⟩⟩

#print axioms place_same
#print axioms exact_round
#print axioms exact_same
#print axioms exact_follows
#print axioms first_finds
#print axioms quiet_accepts
end bald_layout_bin_merge_dedup

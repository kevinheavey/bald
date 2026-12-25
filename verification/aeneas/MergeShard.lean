import MergeClasses
import MergeRows

/-! One shard of all merged sections. The sections come one after another, and
those of one output name add to one table. In the end the table has every
fragment at the place that its result names. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- What one table contributes to the shard. -/
structure Share where
  «section» : Std.Usize
  own : Slice FragScan
  long : Slice LongFrag
  start : Nat
  align : Std.U64
  output : Nat

/-- Share `x` is that of table `j`. -/
def Takes {n : Std.Usize} (i : ShardInputs n) (sh : Std.Usize) (j : Nat) (x : Share) : Prop :=
  ∃ (id : MergeInputId) (first offset : Std.Usize) (ni : MergeNameId), i.tables.val[j]? = some id ∧ x.section.val = place id ∧
    shard_part i.scans x.section sh = ok (x.own,x.long,offset) ∧ i.starts.val[j]? = some first ∧ x.start = first.val + offset.val ∧
    i.names.val[x.section.val]? = some ni ∧ x.output = ni.val ∧ i.aligns.val[x.section.val]? = some x.align

/-- One step of a merge is right. `Holds m n kept` says that the table of name `n` knows only
fragments in `kept`. Results are only right while the shard is small. -/
structure Honest {M K : Type} (inst : SectionMerge M) (words : List Nat) (limit : Nat) (Ready : Share → Nat → Prop)
    (Place : Share → Owned K → FragScan → Nat → Bool → Prop) (Holds : M → Nat → List (Owned K) → Prop) : Prop where
  step : ∀ (m : M) (x : Share) (cost : Nat) (start slot : Std.Usize) (top : Std.U64) (kept : List (Owned K)), Ready x cost → start.val = x.start → slot.val = x.output →
    top.val + cost < 2^63 → (top.val < limit → Book kept top.val ∧ Holds m x.output kept) → Gives (inst.merge m slot (x.own,x.long) x.section start x.align top) fun r =>
      top.val ≤ r.1.val ∧ r.1.val ≤ top.val + cost ∧
      (r.1.val < limit → ∃ after, kept <:+ after ∧ Book after r.1.val ∧
        Found (Place x) x.own.val (words.drop x.start) after ∧ Holds r.2 x.output after) ∧
      ∀ other ≠ x.output, ∀ old, Holds m other old → Holds r.2 other old

/-- What is known about each name after the first k tables. -/
structure Upto {M K : Type} {n : Std.Usize} (i : ShardInputs n) (sh : Std.Usize) (words : List Nat) (limit : Nat) (cost : Nat → Nat)
    (Place : Share → Owned K → FragScan → Nat → Bool → Prop) (Holds : M → Nat → List (Owned K) → Prop) (k : Nat)
    (ends aligns : List Std.U64) (m : M) : Prop where
  small : ∀ (v : Nat) (top : Std.U64), ends[v]? = some top → top.val ≤ ((List.range k).map cost).sum
  found : ∀ (v : Nat) (top : Std.U64), ends[v]? = some top → top.val < limit → ∃ kept, Book kept top.val ∧ Holds m v kept ∧
    ∀ j < k, ∀ x, Takes i sh j x → x.output = v → Found (Place x) x.own.val (words.drop x.start) kept
  align : ∀ j < k, ∀ x, Takes i sh j x → x.own.val ≠ [] → ∃ most, aligns[x.output]? = some most ∧ x.align.val ≤ most.val
  /-- Each of them is the alignment of one of these sections, or 1. -/
  given : ∀ a ∈ aligns, a = 1#u64 ∨ ∃ j < k, ∃ x, Takes i sh j x ∧ x.align = a

theorem takes_same {n : Std.Usize} {i : ShardInputs n} {sh : Std.Usize} {j : Nat} {x y : Share} (a : Takes i sh j x) (b : Takes i sh j y) : x = y := by
  obtain ⟨id,first,off,ni,h1,h2,h3,h4,h5,h6,h7,h8⟩ := a
  obtain ⟨id',first',off',ni',g1,g2,g3,g4,g5,g6,g7,g8⟩ := b
  rw [h1] at g1; cases g1
  have : x.section = y.section := (UScalar.eq_equiv ..).mpr (h2.trans g2.symm)
  rw [← this] at g3 g6 g8
  rw [h3] at g3; rw [h4] at g4; rw [h6] at g6; rw [h8] at g8
  cases g4; cases g6
  have g8 := Option.some.inj g8
  simp only [ok.injEq,Prod.mk.injEq] at g3
  obtain ⟨o,l,f⟩ := g3
  subst f
  cases x; cases y
  simp only [Share.mk.injEq]
  exact ⟨this,o,l,h5.trans g5.symm,g8,h7.trans g7.symm⟩

theorem max_val (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

theorem empty_iff {T : Type} (s : Slice T) : Gives (core.slice.Slice.is_empty s) fun b => (b = true ↔ s.val = []) := by
  intro b ran
  unfold core.slice.Slice.is_empty at ran
  have := (show _ = b by simpa using ran)
  rw [← this]
  simp [Slice.length]

theorem merge_shard_sound {M K : Type} {n : Std.Usize} {inst : SectionMerge M} {words : List Nat} {limit : Nat} {Ready : Share → Nat → Prop}
    {Place : Share → Owned K → FragScan → Nat → Bool → Prop} {Holds : M → Nat → List (Owned K) → Prop}
    (honest : Honest inst words limit Ready Place Holds) (sh : Std.Usize) (i : ShardInputs n) (cost : Nat → Nat)
    (ready : ∀ j x, Takes i sh j x → Ready x (cost j)) (room : ((List.range i.tables.val.length).map cost).sum < 2^63)
    (near : ∀ j x, Takes i sh j x → x.start ≤ Std.Usize.max) (ends aligns : Slice Std.U64) (zero : ∀ top ∈ ends.val, top.val = 0) (ones : ∀ a ∈ aligns.val, a = 1#u64) (m : M) (blank : ∀ v, Holds m v []) :
    Gives (merge_shard inst sh i ends aligns m) fun r =>
      Upto i sh words limit cost Place Holds i.tables.val.length r.1.val r.2.1.val r.2.2 := by
  have sums {a b : Nat} (le : a ≤ b) : ((List.range a).map cost).sum ≤ ((List.range b).map cost).sum := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [List.range_add,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  unfold merge_shard
  dsimp only
  unfold merge_shard_loop
  refine Gives.loops (fun x => ∃ k, k ≤ i.tables.val.length ∧ x.1.start.val = k ∧ x.1.end.val = i.tables.val.length ∧
      Upto i sh words limit cost Place Holds k x.2.1.val x.2.2.1.val x.2.2.2) ?_
    ⟨0,Nat.zero_le _,rfl,by simp,fun v top at_ => by simp [zero top (List.mem_of_getElem? at_)],
      fun v top at_ _ => ⟨[],trivial,blank v,fun j lt => absurd lt (Nat.not_lt_zero _)⟩,fun j lt => absurd lt (Nat.not_lt_zero _),fun a ma => .inl (ones a ma)⟩
  rintro ⟨range,ends,aligns,m⟩ ⟨k,within,at_,stop,small,found,most,given⟩
  dsimp only at at_ stop small found most given
  have wider : ∀ a ∈ aligns.val, a = 1#u64 ∨ ∃ j < k+1, ∃ x, Takes i sh j x ∧ x.align = a := fun a ma =>
    (given a ma).imp_right fun ⟨j,lt,rest⟩ => ⟨j,Nat.lt_succ_of_lt lt,rest⟩
  unfold merge_shard_loop.body
  dsimp only [uncurry]
  refine Gives.step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = i.tables.val.length := by have := over rfl; omega
    exact Gives.ret ⟨small,found,most,given⟩
  | some table =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine Gives.step fun id id_ => Gives.step fun «section» section_ => Gives.step fun part part_ => ?_
    have id_ := at_slice id id_
    rw [at_] at id_
    have section_ := (index_place id).gives' «section» section_
    obtain ⟨own,long,offset⟩ := part
    refine Gives.step fun b b_ => ?_
    have b_ := empty_iff own b b_
    have later : ((List.range (k+1)).map cost).sum = ((List.range k).map cost).sum + cost k := by
      rw [List.range_succ,List.map_append,List.sum_append]; simp
    cases b with
    | true =>
      have none_ : own.val = [] := b_.mp rfl
      have mine (x : Share) (t : Takes i sh k x) : x.own.val = [] := by
        obtain ⟨id',_,off',_,h1,h2,h3,_⟩ := t
        rw [id_] at h1; cases h1
        have : x.section = «section» := (UScalar.eq_equiv ..).mpr (h2.trans section_.symm)
        rw [this,part_] at h3
        simp only [ok.injEq,Prod.mk.injEq] at h3
        rw [← h3.1]
        exact none_
      simp only [ite_true]
      refine Gives.ret ⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,fun v top here => ?_,fun v top here lim => ?_,
        fun j lt' x t some_ => ?_,wider⟩
      · have := small v top here; omega
      · obtain ⟨kept,book,holds,each⟩ := found v top here lim
        refine ⟨kept,book,holds,fun j lt' x t eq => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
        · exact each j lt' x t eq
        · intro a f w bad
          rw [mine x t] at bad
          simp at bad
      · rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
        · exact most j lt' x t some_
        · exact absurd (mine x t) some_
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine Gives.step fun ni ni_ => Gives.step fun slot name_ => Gives.step fun align align_ => Gives.step fun old old_ => ?_
      simp only [lift,bind_ok]
      refine Gives.step fun aligns1 set_ => Gives.step fun first first_ => ?_
      have ni_ := at_slice ni ni_
      have name_ : slot.val = ni.val := by
        unfold MergeNameId.index at name_
        have : (UScalar.cast .Usize ni : Std.Usize) = slot := by simpa using name_
        rw [← this]
        exact small_size ni
      have align_ := at_slice align align_
      have old_ := at_slice old old_
      have set_ := set_slice aligns1 set_
      have first_ := at_slice first first_
      rw [at_] at first_
      let x : Share := ⟨«section»,own,long,first.val + offset.val,align,ni.val⟩
      have takes : Takes i sh k x := ⟨id,first,offset,ni,id_,section_,part_,first_,rfl,ni_,rfl,align_⟩
      obtain ⟨start,run,wraps,sum⟩ := Straight.plusSize first offset (near k x takes)
      simp only [run,wraps,bind_ok]
      refine Gives.step fun top top_ => Gives.step fun r ran => ?_
      have top_ := at_slice top top_
      rw [name_] at old_ top_ set_
      have low := small _ top top_
      have total := sums (show k + 1 ≤ i.tables.val.length by omega)
      rw [later] at total
      have before_ : ∃ kept, top.val < limit → (Book kept top.val ∧ Holds m ni.val kept) ∧
          ∀ j < k, ∀ x, Takes i sh j x → x.output = ni.val → Found (Place x) x.own.val (words.drop x.start) kept := by
        by_cases lim : top.val < limit
        · obtain ⟨kept,book,holds,each⟩ := found _ top top_ lim
          exact ⟨kept,fun _ => ⟨⟨book,holds⟩,each⟩⟩
        · exact ⟨[],fun lim' => absurd lim' lim⟩
      obtain ⟨kept,known⟩ := before_
      obtain ⟨up,least,good,others⟩ := honest.step m x (cost k) start slot top kept (ready k x takes) sum name_ (by omega)
        (fun lim => (known lim).1) r ran
      obtain ⟨top1,m1⟩ := r
      dsimp only at up least good others ⊢
      refine Gives.step fun ends1 put_ => Gives.ret ?_
      have put_ := set_slice ends1 put_
      rw [name_] at put_
      have now (v : Nat) (t : Std.U64) (here : ends1.val[v]? = some t) : (v = ni.val ∧ t = top1) ∨ (v ≠ ni.val ∧ ends.val[v]? = some t) := by
        rw [put_.2,List.getElem?_set] at here
        split at here
        · rename_i eq
          split at here
          · cases here; exact .inl ⟨eq.symm,rfl⟩
          · cases here
        · rename_i ne
          exact .inr ⟨fun eq => ne eq.symm,here⟩
      refine ⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,fun v t here => ?_,fun v t here lim => ?_,fun j lt' y ty some_ => ?_,fun a ma => ?_⟩
      · rcases now v t here with ⟨_,rfl⟩ | ⟨_,here⟩
        · omega
        · have := small v t here; omega
      · rcases now v t here with ⟨rfl,rfl⟩ | ⟨ne,here⟩
        · have each := (known (by omega)).2
          obtain ⟨after,grows,book',mine,holds'⟩ := good lim
          refine ⟨after,book',holds',fun j lt' y ty eq => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
          · intro a f w one two
            obtain ⟨e,me,rest⟩ := each j lt' y ty eq a f w one two
            exact ⟨e,grows.subset me,rest⟩
          · rw [takes_same ty takes]
            exact mine
        · obtain ⟨kept,book,holds,each⟩ := found v t here lim
          refine ⟨kept,book,others v ne kept holds,fun j lt' y ty eq => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
          · exact each j lt' y ty eq
          · rw [takes_same ty takes] at eq
            exact absurd eq.symm ne
      · have big : ∀ (u : Nat) (a : Std.U64), aligns.val[u]? = some a → ∃ b : Std.U64, aligns1.val[u]? = some b ∧ a.val ≤ b.val := by
          intro u a here
          rw [set_.2,List.getElem?_set]
          split
          · rename_i eq
            subst eq
            rw [old_] at here
            cases here
            exact ⟨_,ite_eq_left set_.1,by rw [max_val]; exact Nat.le_max_left ..⟩
          · exact ⟨a,here,le_refl _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
        · obtain ⟨a,here,le⟩ := most j lt' y ty some_
          obtain ⟨b,there,le'⟩ := big _ a here
          exact ⟨b,there,le.trans le'⟩
        · rw [takes_same ty takes]
          refine ⟨_,by rw [set_.2,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old_).1],?_⟩
          rw [max_val]
          exact Nat.le_max_right ..
      · dsimp only at ma
        rw [set_.2] at ma
        rcases List.mem_or_eq_of_mem_set ma with ma | rfl
        · exact wider a ma
        · unfold core.cmp.impls.OrdU64.max
          split
          · exact wider old (List.mem_of_getElem? old_)
          · exact .inr ⟨_,Nat.lt_succ_self _,x,takes,rfl⟩

/-! ## Both kinds of tables

`merge` of ExactMerge and HashedMerge takes the results of the section, picks
the loop for its alignment and stores the table of the name. -/

/-- A table and a list of writes for each output name. -/
structure Tables (T S : Type) where
  table : Nat → T
  sink : Nat → S

def Tables.put {T S : Type} (m : Tables T S) (v : Nat) (t : T) (s : S) : Tables T S :=
  ⟨fun u => if u = v then t else m.table u,fun u => if u = v then s else m.sink u⟩

def window {α : Type} (l : Slice α) (start count : Nat) : Result (Slice α) :=
  if start + count ≤ l.val.length then
    ok (Slice.from ((l.val.drop start).take count) (by have := l.property; simp only [List.length_take,List.length_drop]; omega))
  else fail .panic

theorem window_words {α : Type} (value : α → Nat) (l : Slice α) (start count : Nat) : Gives (window l start count) fun w =>
    w.val.map value = ((l.val.map value).drop start).take count := by
  unfold window
  split
  · refine Gives.ret ?_
    simp [List.map_take,List.map_drop]
  · exact fun x bad => by simp at bad

/-- The words of this share are those from its start on. -/
theorem found_from {K : Type} {Place : Owned K → FragScan → Nat → Bool → Prop} {own : List FragScan} {words : List Nat} {start : Nat}
    {kept after : List (Owned K)} (h : Merged Place own ((words.drop start).take own.length) kept after own.length) :
    Found Place own (words.drop start) after := by
  intro a f w one two
  have lt := (List.getElem?_eq_some_iff.mp one).1
  exact h.each a lt f w one (by rw [List.getElem?_take_of_lt lt]; exact two)

/-- Lengths and alignments are as the loops need them. -/
def Sound (x : Share) (cost : Nat) : Prop := (∃ k, x.align.val = 2^k) ∧ ∃ size : FragScan → Nat,
  (∀ f ∈ x.own.val, ∀ l, FragScan.len f x.long = ok l → 0 < l.val ∧ l.val ≤ size f) ∧ left_over size x.align.val x.own.val 0 ≤ cost

def exactMerge {T S : Type} (inst : ExactTable T) (sinks : Sink S) (data : Nat → Slice Std.U8) (results : Slice ExactResult) :
    SectionMerge (Tables T S) := ⟨fun m slot own sec start align top => do
  let out ← window results start.val own.1.val.length
  let (t,top1,s) ← dedup_exact (align.val ≠ 1) inst sinks own (data sec.val) (m.table slot.val) out align top (m.sink slot.val)
  ok (top1,m.put slot.val t s)⟩

theorem exact_honest {T S : Type} (inst : ExactTable T) (sinks : Sink S) (data : Nat → Slice Std.U8) (results : Slice ExactResult)
    (knows : T → Bytes → Nat → Prop) (table : ∀ sec, HonestTable inst (data sec) knows) :
    Honest (exactMerge inst sinks data results) (results.val.map fun w => w.1.val) (2^32) Sound
      (fun x => PlacedExact (data x.section.val) x.long x.align.val)
      (fun m v kept => ∀ b o, knows (m.table v) b o → ∃ e ∈ kept, e.key = b ∧ e.out = o ∧ e.len = b.length) := by
  refine ⟨fun m x cost start slot top kept ready start_ slot_ room known => ?_⟩
  obtain ⟨pow,size,sized,cheap⟩ := ready
  dsimp only [exactMerge]
  refine Gives.step fun out out_ => ?_
  have words := window_words (fun w : ExactResult => w.1.val) results _ _ out out_
  refine Gives.step fun r ran => ?_
  obtain ⟨t,top1,s⟩ := r
  refine Gives.ret ?_
  dsimp only
  rw [slot_] at ran ⊢
  obtain ⟨up,most,good⟩ := dedup_exact_sound inst sinks (decide (x.align.val ≠ 1)) x.own x.long (data x.section.val) knows (table _) (m.table x.output)
    out x.align top (m.sink x.output) size sized pow (by simp) kept known (by omega) _ ran
  refine ⟨up,by dsimp only at most; omega,fun lim => ?_,fun other ne old holds => ?_⟩
  · obtain ⟨after,merged,book,holds⟩ := good lim
    rw [words,start_] at merged
    exact ⟨after,merged.grows,book,found_from merged,by simpa [Tables.put] using holds⟩
  · simpa [Tables.put,ne] using holds

def hashedMerge {S : Type} (sinks : Sink S) (hashed2 : Bool) (data : Nat → Slice Std.U8) (results : Slice Cell) :
    SectionMerge (Tables long_table.Table S) := ⟨fun m slot own sec start align top => do
  let out ← window results start.val own.1.val.length
  let (t,top1,s) ← dedup_hashed (align.val ≠ 1) hashed2 sinks own (data sec.val) (m.table slot.val) out align top (m.sink slot.val)
  ok (top1,m.put slot.val t s)⟩

theorem hashed_honest {S : Type} (sinks : Sink S) (hashed2 : Bool) (data : Nat → Slice Std.U8) (results : Slice Cell) :
    Honest (hashedMerge sinks hashed2 data results) (results.val.map fun w => w.1.val) (2^31 + 1) Sound
      (fun x => Placed hashed2 (data x.section.val) x.long x.align.val) (fun m v kept => Among (Known kept) (m.table v).slots) := by
  refine ⟨fun m x cost start slot top kept ready start_ slot_ room known => ?_⟩
  obtain ⟨pow,size,sized,cheap⟩ := ready
  dsimp only [hashedMerge]
  refine Gives.step fun out out_ => ?_
  have words := window_words (fun w : Cell => w.1.val) results _ _ out out_
  refine Gives.step fun r ran => ?_
  obtain ⟨t,top1,s⟩ := r
  refine Gives.ret ?_
  dsimp only
  rw [slot_] at ran ⊢
  obtain ⟨up,most,good⟩ := dedup_hashed_sound sinks (decide (x.align.val ≠ 1)) hashed2 x.own x.long (data x.section.val) (m.table x.output)
    out x.align top (m.sink x.output) size sized pow (by simp) kept (fun le => known (by omega)) (by omega) _ ran
  refine ⟨up,by dsimp only at most; omega,fun lim => ?_,fun other ne old holds => ?_⟩
  · obtain ⟨after,merged,book,holds⟩ := good (by dsimp only; omega)
    rw [words,start_] at merged
    exact ⟨after,merged.grows,book,found_from merged,by simpa [Tables.put] using holds⟩
  · simpa [Tables.put,ne] using holds

#print axioms merge_shard_sound
#print axioms exact_honest
#print axioms hashed_honest
end bald_layout_bin_merge_dedup

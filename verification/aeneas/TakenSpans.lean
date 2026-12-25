import ElfReplaceSpans
import Straight

/-! The ranges that a patch has taken, in a tree of disjoint spans. A question whether one meets another gets the answer of a
look through all of them. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map bald_elf_replace_spans
namespace TakenSpans
set_option linter.unusedSimpArgs false

abbrev Range := Std.U64 × Std.U64
abbrev G := core.alloc.AllocatorCloneGlobal
def key (x : Std.U64) : Nat := x.val

theorem compares : Compares core.cmp.OrdU64 key := by
  intro k q
  simp [core.cmp.OrdU64,core.cmp.impls.OrdU64.cmp,liftFun2,lift,key]

/-- An address in a range. -/
def Holds (r : Range) (p : Nat) : Prop := r.1.val ≤ p ∧ p < r.1.val + r.2.val

/-- Two ranges meet: each starts before the end of the other. -/
def Meets (a b : Range) : Prop := a.1.val < b.1.val + b.2.val ∧ b.1.val < a.1.val + a.2.val

theorem saturated (x y : Std.U64) : (core.num.U64.saturating_add x y).val = min (2^64 - 1) (x.val + y.val) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat 64 (min (2^64 - 1) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- The ends of a nonempty range, the last address if it goes beyond. -/
theorem new_ok (r : Range) : ∃ o, Occupied.new r.1 r.2 = ok o ∧ match o with
    | none => r.2.val = 0
    | some s => 0 < r.2.val ∧ s.first = r.1 ∧ s.last.val = min (2^64 - 1) (r.1.val + r.2.val - 1) := by
  have spec := Std.U64.checked_sub_bv_spec r.2 1#u64
  cases eq : Std.U64.checked_sub r.2 1#u64 <;> rw [eq] at spec <;> simp at spec
  · exact ⟨none,by simp [Occupied.new,eq,core.option.Try.branch,core.option.FromResidual.from_residual,lift],by simpa using spec⟩
  · rename_i n
    refine ⟨some ⟨r.1,core.num.U64.saturating_add r.1 n⟩,by simp [Occupied.new,eq,core.option.Try.branch,lift],by omega,rfl,?_⟩
    simp only [saturated]; omega

theorem least (a b : Std.U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdU64.min]; split <;> simp_all
  omega

theorem most (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdU64.max]; split <;> simp_all
  omega

theorem union_ok (a b : Occupied) : ∃ u, Occupied.union a b = ok u ∧ u.first.val = min a.first.val b.first.val ∧
    u.last.val = max a.last.val b.last.val := by
  exact ⟨_,by simp only [Occupied.union,lift,bind_ok]; rfl,least ..,most ..⟩

/-- Recorded entries share an address exactly if the ranges do. -/
theorem overlap_exact (a b : Range) : ∃ r, ranges_overlap a b = ok r ∧ (r = true ↔ ∃ p, p < 2^64 ∧ Holds a p ∧ Holds b p) := by
  obtain ⟨x,rx,ix⟩ := new_ok a
  obtain ⟨y,ry,iy⟩ := new_ok b
  have ha : a.1.val < 2^64 := a.1.bv.isLt
  have hb : b.1.val < 2^64 := b.1.bv.isLt
  cases x with
  | none =>
    refine ⟨false,by simp only [ranges_overlap,uncurry,rx,ry,bind_ok],?_⟩
    simp only [Bool.false_eq_true,false_iff]; rintro ⟨p,_,h,_⟩
    simp only at ix; unfold Holds at h; omega
  | some x =>
    cases y with
    | none =>
      refine ⟨false,by simp only [ranges_overlap,uncurry,rx,ry,bind_ok],?_⟩
      simp only [Bool.false_eq_true,false_iff]; rintro ⟨p,_,_,h⟩
      simp only at iy; unfold Holds at h; omega
    | some y =>
      obtain ⟨sa,fa,la⟩ := ix
      obtain ⟨sb,fb,lb⟩ := iy
      refine ⟨decide (x.first.val ≤ y.last.val ∧ y.first.val ≤ x.last.val),?_,?_⟩
      · simp only [ranges_overlap,uncurry,rx,ry,bind_ok,UScalar.le_equiv]
        split <;> simp_all
      · rw [decide_eq_true_iff,fa,fb,la,lb]
        constructor
        · intro h; exact ⟨max a.1.val b.1.val,by omega,by unfold Holds; omega,by unfold Holds; omega⟩
        · rintro ⟨p,lt,h,h'⟩; unfold Holds at h h'; omega

theorem kept {V : Type} (low : core.ops.range.Bound Std.U64) (from_ : Nat → Bool)
    (is : ∀ k, above core.cmp.OrdU64 low k = ok (from_ k.val)) (xs : List (Std.U64 × V)) :
    between (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 low .Unbounded xs = ok (xs.filter fun e => from_ e.1.val) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [between,core.borrow.Borrow.Blanket.borrow,bind_ok,is,below,ih,ite_true]
    cases h : from_ e.1.val <;> simp [h]

/-- The entries from a key on. -/
theorem from_ok {V : Type} (m : BTreeMap Std.U64 V alloc.alloc.Global) (q : Std.U64) (fresh : m.allocated = false → m.entries = []) :
    BTreeMap.range G core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 (core.ops.range.BoundsRangeFrom Std.U64) m ⟨q⟩ =
      ok ⟨m.entries.filter fun e => decide (q.val ≤ e.1.val)⟩ := by
  cases has : m.allocated
  · simp [BTreeMap.range,has,fresh has]
  · have run := kept (V := V) (.Included q) (fun k => decide (q.val ≤ k)) (fun k => by
      refine (Straight.pass (compares k q) _).trans ?_
      simp only [key]
      rcases Nat.lt_trichotomy k.val q.val with h | h | h
      · rw [Nat.compare_eq_lt.mpr h,decide_eq_false (by omega)]; rfl
      · rw [Nat.compare_eq_eq.mpr h,decide_eq_true (by omega)]; rfl
      · rw [Nat.compare_eq_gt.mpr h,decide_eq_true (by omega)]; rfl) m.entries
    simp [BTreeMap.range,has,core.ops.range.BoundsRangeFrom.start_bound,core.ops.range.BoundsRangeFrom.end_bound,validate,run]

theorem after_ok {V : Type} (m : BTreeMap Std.U64 V alloc.alloc.Global) (q : Std.U64) (fresh : m.allocated = false → m.entries = []) :
    BTreeMap.range G core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 (core.ops.range.BoundsPair Std.U64) m
      (.Excluded q,.Unbounded) = ok ⟨m.entries.filter fun e => decide (q.val < e.1.val)⟩ := by
  cases has : m.allocated
  · simp [BTreeMap.range,has,fresh has]
  · have run := kept (V := V) (.Excluded q) (fun k => decide (q.val < k)) (fun k => by
      refine (Straight.pass (compares k q) _).trans ?_
      simp only [key]
      rcases Nat.lt_trichotomy k.val q.val with h | h | h
      · rw [Nat.compare_eq_lt.mpr h,decide_eq_false (by omega)]; rfl
      · rw [Nat.compare_eq_eq.mpr h,decide_eq_false (by omega)]; rfl
      · rw [Nat.compare_eq_gt.mpr h,decide_eq_true (by omega)]; rfl) m.entries
    simp [BTreeMap.range,has,core.ops.range.BoundsPair.start_bound,core.ops.range.BoundsPair.end_bound,validate,run]

/-- The first entry of those that a test keeps. -/
theorem head_first {V : Type} {xs : List (Std.U64 × V)} (sorted : Ordered key xs) (p : Std.U64 × V → Bool) :
    match (xs.filter p).head? with
    | none => ∀ e ∈ xs, p e = false
    | some e => e ∈ xs ∧ p e = true ∧ ∀ x ∈ xs, p x = true → x = e ∨ e.1.val < x.1.val := by
  have order := sorted.sublist (List.filter_sublist (p := p))
  cases h : xs.filter p with
  | nil => simpa using List.filter_eq_nil_iff.mp h
  | cons e l =>
    rw [h] at order
    have mem : e ∈ xs.filter p := by rw [h]; simp
    obtain ⟨a,b⟩ := List.mem_filter.mp mem
    refine ⟨a,b,fun x hx px => ?_⟩
    have : x ∈ e :: l := h ▸ List.mem_filter.mpr ⟨hx,px⟩
    rcases List.mem_cons.mp this with rfl | m
    · exact .inl rfl
    · exact .inr ((List.pairwise_cons.mp order).1 x m)

theorem insert_ok {V : Type} (m : BTreeMap Std.U64 V alloc.alloc.Global) (k : Std.U64) (v : V) (sorted : Ordered key m.entries)
    (room : m.entries.length + 1 ≤ Std.Usize.max) :
    ∃ o m', BTreeMap.insert G core.cmp.OrdU64 m k v = ok (o,m') ∧ m'.allocated = true ∧ m'.entries.length ≤ m.entries.length + 1 ∧
      Ordered key m'.entries ∧ ∀ e, e ∈ m'.entries ↔ e = (k,v) ∨ (e ∈ m.entries ∧ e.1.val ≠ k.val) := by
  obtain ⟨l,h,r,run,cut⟩ := split.spec compares k sorted
  have stored : (h.map Prod.fst).getD k = k := by
    cases h with
    | none => rfl
    | some e => exact UScalar.eq_of_val_eq (cut.equal e rfl)
  have size := congrArg List.length cut.join
  simp only [List.length_append] at size
  have fit : (l ++ (k,v) :: r).length ≤ Std.Usize.max := by simp only [List.length_append,List.length_cons]; omega
  refine ⟨_,_,by simp only [BTreeMap.insert,run,bind_ok,uncurry,stored,ite_eq_left fit]; rfl,rfl,?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons]; omega
  · have := cut.sorted sorted v; rwa [stored] at this
  · intro e
    rw [cut.join]
    simp only [List.mem_append,List.mem_cons]
    have hl := cut.before e
    have hh := cut.equal e
    have hr := cut.after e
    simp only [key] at hl hh hr
    cases h with
    | none =>
      simp only [Option.toList_none,List.not_mem_nil,or_false]
      constructor
      · rintro (h | h | h)
        · exact .inr ⟨.inl h,Nat.ne_of_lt (hl h)⟩
        · exact .inl h
        · exact .inr ⟨.inr h,Nat.ne_of_gt (hr h)⟩
      · rintro (h | ⟨h | h,_⟩) <;> simp [h]
    | some x =>
      simp only [Option.toList_some,List.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact .inr ⟨.inl (.inl h),Nat.ne_of_lt (hl h)⟩
        · exact .inl h
        · exact .inr ⟨.inr h,Nat.ne_of_gt (hr h)⟩
      · rintro (h | ⟨(h | h) | h,no⟩)
        · simp [h]
        · simp [h]
        · exact absurd (hh (by simp [h])) no
        · simp [h]

theorem remove_ok {V : Type} (m : BTreeMap Std.U64 V alloc.alloc.Global) (k : Std.U64) (sorted : Ordered key m.entries)
    (there : ∃ e ∈ m.entries, e.1 = k) :
    ∃ o m', BTreeMap.remove G (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64 m k = ok (o,m') ∧
      m'.allocated = m.allocated ∧ m'.entries.length + 1 = m.entries.length ∧
      Ordered key m'.entries ∧ ∀ e, e ∈ m'.entries ↔ e ∈ m.entries ∧ e.1.val ≠ k.val := by
  obtain ⟨l,h,r,run,cut⟩ := split.spec compares k sorted
  have hl := cut.before
  have hh := cut.equal
  have hr := cut.after
  simp only [key] at hl hh hr
  have hit : ∃ x, h = some x := by
    cases h with
    | some x => exact ⟨x,rfl⟩
    | none =>
      obtain ⟨e,m,rfl⟩ := there
      rw [cut.join] at m
      simp only [Option.toList_none,List.append_nil,List.mem_append] at m
      rcases m with m | m
      · exact absurd (hl e m) (Nat.lt_irrefl _)
      · exact absurd (hr e m) (Nat.lt_irrefl _)
  obtain ⟨x,rfl⟩ := hit
  refine ⟨_,⟨l ++ r,m.allocated⟩,by simp only [BTreeMap.remove,run,bind_ok,uncurry]; rfl,rfl,?_,?_,?_⟩
  · have := congrArg List.length cut.join
    simp only [List.length_append,Option.toList_some,List.length_singleton] at this ⊢; omega
  · rw [cut.join] at sorted
    exact sorted.sublist ((List.sublist_append_left l _).append (List.Sublist.refl r))
  · intro e
    rw [cut.join]
    simp only [List.mem_append,Option.toList_some,List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨.inl (.inl h),Nat.ne_of_lt (hl e h)⟩
      · exact ⟨.inr h,Nat.ne_of_gt (hr e h)⟩
    · rintro ⟨(h | h) | h,no⟩
      · exact .inl h
      · exact absurd (hh e (by simp [h])) no
      · exact .inr h

/-- An address with a range on it, and one with a range on both sides. -/
def Covered (l : List Range) (p : Nat) : Prop := ∃ r ∈ l, Holds r p
def Crossed (l : List Range) (p : Nat) : Prop := ∃ r ∈ l, r.1.val < p ∧ p < r.1.val + r.2.val

/-- Overlapping ranges make up all of a span. Two that only touch do not make one. -/
def Solid (l : List Range) (first last : Nat) : Prop := Covered l first ∧ ∀ p, first < p → p ≤ last → Crossed l p

theorem Solid.more {l : List Range} {a b : Nat} (r : Range) (h : Solid l a b) : Solid (l ++ [r]) a b :=
  ⟨h.1.imp fun _ h => ⟨by simp [h.1],h.2⟩,fun p x y => (h.2 p x y).imp fun _ h => ⟨by simp [h.1],h.2⟩⟩

theorem Solid.join {l : List Range} {a b c d : Nat} (x : Solid l a b) (y : Solid l c d) (m : c ≤ b) (n : a ≤ d) :
    Solid l (min a c) (max b d) := by
  refine ⟨?_,fun p lo hi => ?_⟩
  · rcases Nat.le_total a c with h | h
    · rw [Nat.min_eq_left h]; exact x.1
    · rw [Nat.min_eq_right h]; exact y.1
  · by_cases one : a < p ∧ p ≤ b
    · exact x.2 p one.1 one.2
    · exact y.2 p (by omega) (by omega)

/-- Spans of addresses, each stored under its last one, in order and apart. -/
structure Tree (l : List Range) (m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global) : Prop where
  sorted : Ordered key m.entries
  apart : ∀ a ∈ m.entries, ∀ b ∈ m.entries, a.1.val < b.1.val → a.1.val < b.2.val
  solid : ∀ e ∈ m.entries, e.2.val ≤ e.1.val ∧ Solid l e.2.val e.1.val
  fresh : m.allocated = false → m.entries = []

/-- A range is in the span with these ends. -/
def Under (r : Range) (first last : Nat) : Prop := first ≤ r.1.val ∧ min (2^64 - 1) (r.1.val + r.2.val - 1) ≤ last

/-- While a span joins those that it meets: the tree and the span together cover every range. -/
structure Joining (l : List Range) (top size : Nat) (m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global) (first last : Std.U64) : Prop where
  tree : Tree l m
  order : first.val ≤ last.val
  solid : Solid l first.val last.val
  covers : ∀ r ∈ l, 0 < r.2.val → (∃ e ∈ m.entries, Under r e.2.val e.1.val) ∨ Under r first.val last.val
  high : (∀ e ∈ m.entries, e.1.val ≤ top) ∧ last.val ≤ top ∧ (last.val = top ∨ ∃ e ∈ m.entries, e.1.val = top)
  few : m.entries.length ≤ size

/-- Every span left is on one side, or ends with the new one, which replaces it. -/
def Clear (m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global) (first last : Nat) : Prop :=
  ∀ x ∈ m.entries, x.1.val < first ∨ last < x.2.val ∨ (x.1.val = last ∧ first ≤ x.2.val)

theorem join_ok (l : List Range) (top size n : Nat) : ∀ (m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global) (first last : Std.U64),
    m.entries.length = n → Joining l top size m first last →
    ∃ m' a b, Taken.push_loop m first last = ok (m',a,b) ∧ Joining l top size m' a b ∧ Clear m' a.val b.val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m first last len j
    obtain ⟨tree,order,solid,covers,high,few⟩ := j
    have range := from_ok m first tree.fresh
    have head := head_first tree.sorted fun e => decide (first.val ≤ e.1.val)
    rw [Taken.push_loop,loop.eq_1]
    generalize picked : (m.entries.filter fun e => decide (first.val ≤ e.1.val)).head? = o at head
    cases o with
    | none =>
      refine ⟨m,first,last,?_,⟨tree,order,solid,covers,high,few⟩,fun x mx => .inl ?_⟩
      · simp only [Taken.push_loop.body,uncurry,range,bind_ok,Range.next,picked]
      · have := head x mx; simpa using this
    | some e =>
      obtain ⟨me,pe,rest⟩ := head
      simp only [decide_eq_true_eq] at pe rest
      obtain ⟨eo,es⟩ := tree.solid e me
      by_cases past : last.val < e.2.val
      · have gt : e.2 > last := past
        refine ⟨m,first,last,?_,⟨tree,order,solid,covers,high,few⟩,fun x mx => ?_⟩
        · obtain ⟨stop_,at_⟩ := e
          simp only [Taken.push_loop.body,uncurry,range,bind_ok,Range.next,picked,ite_eq_left gt]
        · by_cases before : x.1.val < first.val
          · exact .inl before
          · rcases rest x mx (by omega) with rfl | h
            · exact .inr (.inl past)
            · have := tree.apart e me x mx h; exact .inr (.inl (by omega))
      · have ngt : ¬e.2 > last := past
        obtain ⟨u,joined,uf,ul⟩ := union_ok ⟨first,last⟩ ⟨e.2,e.1⟩
        simp only at uf ul
        have both : Solid l u.first.val u.last.val := by rw [uf,ul]; exact solid.join es (by omega) (by omega)
        have wider (r : Range) (h : Under r first.val last.val) : Under r u.first.val u.last.val := by
          unfold Under at *; omega
        have high' : u.last.val ≤ top := by have := high.1 e me; omega
        by_cases same : u.last = e.1
        · refine ⟨m,u.first,u.last,?_,⟨tree,by omega,both,fun r mr pr => (covers r mr pr).imp id (wider r),
            ⟨high.1,high',high.2.2.imp (fun h => by omega) id⟩,few⟩,fun x mx => ?_⟩
          · obtain ⟨stop_,at_⟩ := e
            simp only [Taken.push_loop.body,uncurry,range,bind_ok,Range.next,picked,ite_eq_right ngt,joined,ite_eq_left same]
          · have sv : u.last.val = e.1.val := congrArg _ same
            by_cases before : x.1.val < first.val
            · have := tree.apart x mx e me (by omega); exact .inl (by omega)
            · rcases rest x mx (by omega) with rfl | h
              · exact .inr (.inr ⟨sv.symm,by omega⟩)
              · have := tree.apart e me x mx h; exact .inr (.inl (by omega))
        · obtain ⟨old,m',gone,alloc_,shorter,sorted',mem⟩ := remove_ok m e.1 tree.sorted ⟨e,me,rfl⟩
          have step : Taken.push_loop.body m first last = ok (.cont (m',u.first,u.last)) := by
            obtain ⟨stop_,at_⟩ := e
            simp only [Taken.push_loop.body,uncurry,range,bind_ok,Range.next,picked,ite_eq_right ngt,joined,ite_eq_right same,gone]
          have one (x) (mx : x ∈ m.entries) (h : x.1.val = e.1.val) : x = e := by
            by_cases before : x.1.val < first.val
            · omega
            · rcases rest x mx (by omega) with rfl | h'
              · rfl
              · omega
          have next : Joining l top size m' u.first u.last := by
            refine ⟨⟨sorted',fun a ma b mb => tree.apart a ((mem a).mp ma).1 b ((mem b).mp mb).1,fun x mx => tree.solid x ((mem x).mp mx).1,
              fun h => ?_⟩,by omega,both,fun r mr pr => ?_,⟨fun x mx => high.1 x ((mem x).mp mx).1,high',?_⟩,by omega⟩
            · rw [alloc_] at h; rw [tree.fresh h] at me; cases me
            · rcases covers r mr pr with ⟨x,mx,h⟩ | h
              · by_cases eq : x.1.val = e.1.val
                · obtain rfl := one x mx eq
                  exact .inr (by unfold Under at *; omega)
                · exact .inl ⟨x,(mem x).mpr ⟨mx,eq⟩,h⟩
              · exact .inr (wider r h)
            · rcases high.2.2 with h | ⟨x,mx,h⟩
              · exact .inl (by omega)
              · by_cases eq : x.1.val = e.1.val
                · exact .inl (by omega)
                · exact .inr ⟨x,(mem x).mpr ⟨mx,eq⟩,h⟩
          obtain ⟨m2,a,b,run,j,c⟩ := ih m'.entries.length (by omega) m' u.first u.last rfl next
          exact ⟨m2,a,b,by simp only [step,bind_ok]; exact run,j,c⟩

/-- What a tree of taken ranges says. -/
structure Good (t : Taken) (l : List Range) : Prop where
  all : t.all.val = l
  tree : Tree l t.spans
  covers : ∀ r ∈ l, 0 < r.2.val → ∃ e ∈ t.spans.entries, Under r e.2.val e.1.val
  high : (∀ e ∈ t.spans.entries, e.1.val ≤ t.greatest_last.val) ∧
    (t.spans.entries ≠ [] → ∃ e ∈ t.spans.entries, e.1.val = t.greatest_last.val) ∧ (t.spans.entries = [] → t.greatest_last.val = 0)
  few : t.spans.entries.length ≤ l.length
  sorted : Ordered key t.points.entries
  points : ∀ x, (x,()) ∈ t.points.entries ↔ ∃ r ∈ l, r.1 = x ∧ r.2.val = 0
  short : t.points.entries.length ≤ l.length
  fresh : t.points.allocated = false → t.points.entries = []

/-- Insert a span that is clear of the others. -/
theorem close {l : List Range} {top size : Nat} {m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global} {first last : Std.U64}
    (j : Joining l top size m first last) (clear : Clear m first.val last.val) (room : size + 1 ≤ Std.Usize.max) :
    ∃ o m', BTreeMap.insert G core.cmp.OrdU64 m last first = ok (o,m') ∧ Tree l m' ∧
      (∀ r ∈ l, 0 < r.2.val → ∃ e ∈ m'.entries, Under r e.2.val e.1.val) ∧
      ((∀ e ∈ m'.entries, e.1.val ≤ top) ∧ ∃ e ∈ m'.entries, e.1.val = top) ∧ m'.entries.length ≤ size + 1 := by
  obtain ⟨tree,order,solid,covers,high,few⟩ := j
  obtain ⟨o,m',run,alloc_,len,sorted,mem⟩ := insert_ok m last first tree.sorted (by omega)
  refine ⟨o,m',run,⟨sorted,fun a ma b mb lt => ?_,fun e me => ?_,fun h => by rw [alloc_] at h; cases h⟩,fun r mr pr => ?_,⟨fun e me => ?_,?_⟩,by omega⟩
  · rcases (mem a).mp ma with rfl | ⟨oa,na⟩ <;> rcases (mem b).mp mb with rfl | ⟨ob,nb⟩
    · omega
    · have := (tree.solid b ob).1
      rcases clear b ob with h | h | h
      · simp only at lt; omega
      · exact h
      · simp only at lt; omega
    · have := (tree.solid a oa).1
      rcases clear a oa with h | h | h
      · exact h
      · simp only at lt; omega
      · simp only at lt; omega
    · exact tree.apart a oa b ob lt
  · rcases (mem e).mp me with rfl | ⟨old,_⟩
    · exact ⟨order,solid⟩
    · exact tree.solid e old
  · rcases covers r mr pr with ⟨x,mx,h⟩ | h
    · by_cases eq : x.1.val = last.val
      · refine ⟨(last,first),(mem _).mpr (.inl rfl),?_⟩
        have := (tree.solid x mx).1
        rcases clear x mx with c | c | c <;> unfold Under at * <;> simp only <;> omega
      · exact ⟨x,(mem x).mpr (.inr ⟨mx,eq⟩),h⟩
    · exact ⟨(last,first),(mem _).mpr (.inl rfl),h⟩
  · rcases (mem e).mp me with rfl | ⟨old,_⟩
    · exact high.2.1
    · exact high.1 e old
  · rcases high.2.2 with h | ⟨x,mx,h⟩
    · exact ⟨(last,first),(mem _).mpr (.inl rfl),h⟩
    · by_cases eq : x.1.val = last.val
      · exact ⟨(last,first),(mem _).mpr (.inl rfl),by simp only; omega⟩
      · exact ⟨x,(mem x).mpr (.inr ⟨mx,eq⟩),h⟩

theorem Tree.more {l : List Range} {m : BTreeMap Std.U64 Std.U64 alloc.alloc.Global} (r : Range) (h : Tree l m) : Tree (l ++ [r]) m :=
  ⟨h.sorted,h.apart,fun e me => ⟨(h.solid e me).1,(h.solid e me).2.more r⟩,h.fresh⟩

/-- Take another range. -/
theorem push_good {t : Taken} {l : List Range} (g : Good t l) (r : Range) (room : l.length < Std.Usize.max) :
    ∃ t', Taken.push t r = ok t' ∧ Good t' (l ++ [r]) := by
  obtain ⟨all,tree,covers,high,few,sorted,points,short,fresh⟩ := g
  have total : t.all.val.length = l.length := by rw [all]
  obtain ⟨v,added,iv⟩ := Straight.result (alloc.vec.Vec.push_spec t.all r (by scalar_tac))
  obtain ⟨o,made,is⟩ := new_ok r
  have grow : (l ++ [r]).length = l.length + 1 := by simp
  cases o with
  | none =>
    simp only at is
    obtain ⟨x,m',ins,alloc_,len,sorted',mem⟩ := insert_ok t.points r.1 () sorted (by omega)
    refine ⟨{ t with all := v, points := m' },by
        obtain ⟨start,size⟩ := r
        simp only [Taken.push,uncurry,added,made,bind_ok,ins],
      ⟨by rw [iv,all],tree.more r,fun s ms ps => ?_,high,by simp only; omega,sorted',fun x => ?_,by simp only; omega,fun h => ?_⟩⟩
    · rcases List.mem_append.mp ms with m | m
      · exact covers s m ps
      · obtain rfl := List.mem_singleton.mp m; omega
    · simp only [mem,points x,Prod.mk.injEq,and_true,List.mem_append,List.mem_singleton]
      constructor
      · rintro (rfl | ⟨⟨s,ms,e,z⟩,_⟩)
        · exact ⟨r,.inr rfl,rfl,is⟩
        · exact ⟨s,.inl ms,e,z⟩
      · rintro ⟨s,ms | rfl,e,z⟩
        · by_cases eq : x.val = r.1.val
          · exact .inl (UScalar.eq_of_val_eq eq)
          · exact .inr ⟨⟨s,ms,e,z⟩,eq⟩
        · exact .inl e.symm
    · simp only at h; rw [alloc_] at h; cases h
  | some s =>
    obtain ⟨pos,sf,sl⟩ := is
    have below : r.1.val < 2^64 := r.1.bv.isLt
    have top : (core.cmp.impls.OrdU64.max t.greatest_last s.last).val = max t.greatest_last.val s.last.val := most ..
    have start : Joining (l ++ [r]) (core.cmp.impls.OrdU64.max t.greatest_last s.last).val l.length t.spans s.first s.last := by
      refine ⟨tree.more r,by rw [sf]; omega,⟨⟨r,by simp,by unfold Holds; rw [sf]; omega⟩,fun p a b => ⟨r,by simp,by rw [sf] at a; omega⟩⟩,
        fun q mq pq => ?_,⟨fun e me => by have := high.1 e me; omega,by omega,?_⟩,few⟩
      · rcases List.mem_append.mp mq with m | m
        · exact .inl (covers q m pq)
        · obtain rfl := List.mem_singleton.mp m
          exact .inr (by unfold Under; rw [sf]; omega)
      · by_cases empty_ : t.spans.entries = [] ∨ t.greatest_last.val ≤ s.last.val
        · rcases empty_ with h | h
          · have := high.2.2 h; exact .inl (by omega)
          · exact .inl (by omega)
        · obtain ⟨e,me,h⟩ := high.2.1 (fun h => empty_ (.inl h))
          exact .inr ⟨e,me,by omega⟩
    have done_ {m a b} (j : Joining (l ++ [r]) (core.cmp.impls.OrdU64.max t.greatest_last s.last).val l.length m a b)
        (c : Clear m a.val b.val) : ∃ o m', BTreeMap.insert G core.cmp.OrdU64 m b a = ok (o,m') ∧
        Good { t with all := v, spans := m', greatest_last := core.cmp.impls.OrdU64.max t.greatest_last s.last } (l ++ [r]) := by
      obtain ⟨o,m',ins,tree',covers',high',few'⟩ := close j c (by omega)
      refine ⟨o,m',ins,⟨by rw [iv,all],tree',covers',⟨high'.1,fun _ => high'.2,fun h => by
        obtain ⟨e,me,_⟩ := high'.2; simp only at h; rw [h] at me; cases me⟩,by simp only; omega,sorted,fun x => ?_,by simp only; omega,fresh⟩⟩
      rw [points x]
      constructor
      · rintro ⟨q,mq,h⟩; exact ⟨q,by simp [mq],h⟩
      · rintro ⟨q,mq,h⟩
        rcases List.mem_append.mp mq with m | m
        · exact ⟨q,m,h⟩
        · obtain rfl := List.mem_singleton.mp m; omega
    by_cases near : s.first ≤ t.greatest_last
    · obtain ⟨m,a,b,run,j,c⟩ := join_ok _ _ _ _ t.spans s.first s.last rfl start
      obtain ⟨o,m',ins,good⟩ := done_ j c
      refine ⟨_,?_,good⟩
      obtain ⟨start,size⟩ := r
      simp only [Taken.push,uncurry,added,made,bind_ok,lift,ite_eq_left near,run,ins]
    · obtain ⟨o,m',ins,good⟩ := done_ start (fun x mx => .inl (by
        have := high.1 x mx
        have : ¬s.first.val ≤ t.greatest_last.val := near
        omega))
      refine ⟨_,?_,good⟩
      obtain ⟨start,size⟩ := r
      simp only [Taken.push,uncurry,added,made,bind_ok,lift,ite_eq_right near,ins]

/-- The tree answers as a look through every range does. -/
theorem meets_exact {t : Taken} {l : List Range} (g : Good t l) (start size : Std.U64) (room : l.length ≤ Std.Usize.max) :
    ∃ b, Taken.meets t start size = ok b ∧ (b = true ↔ ∃ r ∈ l, Meets (start,size) r) := by
  obtain ⟨all,tree,covers,high,few,sorted,points,short,fresh⟩ := g
  have below : start.val < 2^64 := start.bv.isLt
  obtain ⟨stop,ended,inside⟩ : ∃ c, before_end start size = ok c ∧
      ∀ p : Std.U64, before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call c p = ok (decide (p.val < start.val + size.val)) := by
    have spec := Std.U64.checked_add_bv_spec start size
    refine ⟨U64.checked_add start size,by simp only [before_end,lift,bind_ok],fun p => ?_⟩
    have lt : p.val < 2^64 := p.bv.isLt
    cases eq : U64.checked_add start size with
    | none =>
      rw [eq] at spec; simp only at spec
      simp only [before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call,core.option.Option.is_none_or]
      rw [decide_eq_true (by scalar_tac)]
    | some z =>
      rw [eq] at spec; simp only at spec
      simp only [before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call,core.option.Option.is_none_or,
        before_end.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,UScalar.lt_equiv,spec.2.1]
  have head := head_first tree.sorted fun e => decide (start.val ≤ e.1.val)
  have head' := head_first sorted fun e => decide (start.val < e.1.val)
  have range := from_ok t.spans start tree.fresh
  have range' := after_ok t.points start fresh
  have count : t.spans.entries.length < 2^UScalarTy.Usize.numBits := by
    have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
    omega
  have len : BTreeMap.len G t.spans = ok (Std.Usize.ofNatCore _ count) := by simp only [BTreeMap.len,dite_eq_left count]
  generalize picked : (t.spans.entries.filter fun e => decide (start.val ≤ e.1.val)).head? = o at head
  generalize picked' : (t.points.entries.filter fun e => decide (start.val < e.1.val)).head? = o' at head'
  let hit : Bool := match o with | none => false | some e => decide (e.2.val < start.val + size.val)
  let point : Bool := match o' with | none => false | some e => decide (e.1.val - start.val < size.val)
  -- A range with bytes meets the question exactly if the first span from its start on does.
  have spans_ : (start.val ≤ t.greatest_last.val ∧ hit = true) ↔ ∃ r ∈ l, 0 < r.2.val ∧ Meets (start,size) r := by
    constructor
    · rintro ⟨_,h⟩
      cases o with
      | none => exact absurd h (by simp [hit])
      | some e =>
        obtain ⟨me,pe,_⟩ := head
        simp only [decide_eq_true_eq] at pe
        replace h : e.2.val < start.val + size.val := by simpa [hit] using h
        obtain ⟨eo,cov,cross⟩ := tree.solid e me
        by_cases inner : e.2.val < start.val
        · obtain ⟨r,mr,a,b⟩ := cross start.val inner pe
          exact ⟨r,mr,by omega,by unfold Meets; simp only; omega⟩
        · obtain ⟨r,mr,a,b⟩ := cov
          exact ⟨r,mr,by omega,by unfold Meets; simp only; omega⟩
    · rintro ⟨r,mr,pos,m1,m2⟩
      simp only at m1 m2
      obtain ⟨x,mx,u1,u2⟩ := covers r mr pos
      have reach : start.val ≤ x.1.val := by omega
      have := high.1 x mx
      refine ⟨by omega,?_⟩
      cases o with
      | none => have := head x mx; simp only [decide_eq_false_iff_not] at this; omega
      | some e =>
        obtain ⟨me,pe,rest⟩ := head
        rcases rest x mx (by simpa using reach) with rfl | h
        · simp only [hit,decide_eq_true_eq]; omega
        · have := tree.apart e me x mx h
          have := (tree.solid e me).1
          simp only [hit,decide_eq_true_eq]; omega
  have points_ : (1 < size.val ∧ point = true) ↔ ∃ r ∈ l, r.2.val = 0 ∧ Meets (start,size) r := by
    constructor
    · rintro ⟨_,h⟩
      cases o' with
      | none => exact absurd h (by simp [point])
      | some e =>
        obtain ⟨me,pe,_⟩ := head'
        simp only [decide_eq_true_eq] at pe
        replace h : e.1.val - start.val < size.val := by simpa [point] using h
        obtain ⟨r,mr,e1,z⟩ := (points e.1).mp me
        have : r.1.val = e.1.val := by rw [e1]
        exact ⟨r,mr,z,by unfold Meets; simp only; omega⟩
    · rintro ⟨r,mr,z,m1,m2⟩
      simp only at m1 m2
      have mx := (points r.1).mpr ⟨r,mr,rfl,z⟩
      refine ⟨by omega,?_⟩
      cases o' with
      | none => have := head' _ mx; simp only [decide_eq_false_iff_not] at this; omega
      | some e =>
        obtain ⟨me,pe,rest⟩ := head'
        simp only [decide_eq_true_eq] at pe
        rcases rest _ mx (by simp only [decide_eq_true_eq]; omega) with rfl | h
        · simp only [point,decide_eq_true_eq]; omega
        · simp only [point,decide_eq_true_eq]; simp only at h; omega
  have second : (if size > 1#u64 then do
      let r ← BTreeMap.range G core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 (core.ops.range.BoundsPair Std.U64)
        t.points (.Excluded start,.Unbounded)
      let (o,_) ← Range.next r
      core.option.Option.is_some_and Taken.meets.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2TupleBool o (start,size)
      else ok false) = ok (decide (1 < size.val) && point) := by
    have gt : size > 1#u64 ↔ 1 < size.val := UScalar.lt_equiv ..
    by_cases big : 1 < size.val
    · rw [ite_eq_left (gt.mpr big),decide_eq_true big,Bool.true_and]
      simp only [range',bind_ok,Range.next,picked',uncurry]
      cases o' with
      | none => rfl
      | some e =>
        obtain ⟨_,pe,_⟩ := head'
        simp only [decide_eq_true_eq] at pe
        obtain ⟨x,u⟩ := e
        obtain ⟨d,d1,d2,dv⟩ := Straight.minus64 x start (by simp only at pe; omega)
        simp only [core.option.Option.is_some_and,Taken.meets.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2TupleBool.call_once,
          uncurry,d1,d2,lift,bind_ok,UScalar.lt_equiv,dv,point]
    · rw [ite_eq_right (mt gt.mp big),decide_eq_false big]; rfl
  refine ⟨(decide (start.val ≤ t.greatest_last.val) && hit) || (decide (1 < size.val) && point),?_,?_⟩
  · by_cases near : start ≤ t.greatest_last
    · have near' : start.val ≤ t.greatest_last.val := near
      rw [decide_eq_true near',Bool.true_and]
      have ask : (if Std.Usize.ofNatCore _ count = 1#usize then BTreeMap.first_key_value G core.cmp.OrdU64 t.spans else do
          let r ← BTreeMap.range G core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 (core.ops.range.BoundsRangeFrom Std.U64)
            t.spans ⟨start⟩
          let (span,_) ← Range.next r
          ok span) = ok o := by
        split
        · rename_i one
          have one : t.spans.entries.length = 1 := by
            have := congrArg UScalar.val one
            rwa [show (Std.Usize.ofNatCore _ count).val = t.spans.entries.length from UScalar.ofNatCore_val_eq _] at this
          obtain ⟨e,only_⟩ := List.length_eq_one_iff.mp one
          obtain ⟨x,mx,h⟩ := high.2.1 (by rw [only_]; simp)
          rw [only_] at mx picked
          obtain rfl := List.mem_singleton.mp mx
          rw [← picked]
          simp only [BTreeMap.first_key_value,only_]
          have : start.val ≤ x.1.val := by omega
          simp [this]
        · simp only [range,bind_ok,Range.next,picked,uncurry]
      have first : core.option.Option.is_some_and Taken.meets.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2U64Bool o stop =
          ok hit := by
        cases o with
        | none => rfl
        | some e =>
          simp only [core.option.Option.is_some_and,Taken.meets.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1U64Shared2U64Bool.call_once,
            uncurry,inside,hit]
      simp only [Taken.meets,ended,bind_ok,ite_eq_left near,len]
      refine (Straight.pass (Straight.pass ask _ |>.trans first) _).trans ?_
      cases h : hit with
      | true => rfl
      | false => simp only [Bool.false_eq_true,ite_false,Bool.false_or]; exact second
    · have far : ¬start.val ≤ t.greatest_last.val := near
      rw [decide_eq_false far,Bool.false_and,Bool.false_or]
      simp only [Taken.meets,ended,bind_ok,ite_eq_right near,Bool.false_eq_true,ite_false]
      exact second
  · simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [spans_,points_]
    constructor
    · rintro (⟨r,m,_,h⟩ | ⟨r,m,_,h⟩) <;> exact ⟨r,m,h⟩
    · rintro ⟨r,m,h⟩
      rcases Nat.eq_zero_or_pos r.2.val with z | z
      · exact .inr ⟨r,m,z,h⟩
      · exact .inl ⟨r,m,z,h⟩

/-- Nothing is taken at first. -/
theorem fresh_good : Good ⟨alloc.vec.Vec.new _,⟨[],false⟩,0#u64,⟨[],false⟩⟩ [] := by
  refine ⟨rfl,⟨.nil,?_,?_,fun _ => rfl⟩,?_,⟨?_,?_,fun _ => rfl⟩,Nat.le_refl _,.nil,?_,Nat.le_refl _,fun _ => rfl⟩ <;> simp

#print axioms overlap_exact
#print axioms fresh_good
#print axioms push_good
#print axioms meets_exact

end TakenSpans

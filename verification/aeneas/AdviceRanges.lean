import AdviceChunks

/-! The pages advised for a set of read-only mappings are exactly the pages under the acceptable
ones, for any number of ranges, in any order, and any page size that is a power of two. -/
open Aeneas Aeneas.Std Result bald_memory_advice core.iter.adapters core.iter.traits.iterator
namespace AdviceRanges
open AdviceChunks

set_option linter.unusedSimpArgs false

abbrev Page := core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner
def Page.size (p : Page) : Nat := p.inner.val.val

theorem Page.pos (p : Page) : 0 < p.size := Nat.pos_of_ne_zero p.inner.property

/-- `x` is an address inside one of the spans. -/
def Covered (l : List Span) (x : Nat) : Prop := ∃ r ∈ l, r.1.val ≤ x ∧ x < r.1.val + r.2.val

/-- `x` is on a page that the range `r` touches, and `r` is worth advising: it is not empty, starts
at a page, and its last page ends inside the address space. -/
def Wanted (page : Nat) (r : Span) (x : Nat) : Prop :=
  r.2.val ≠ 0 ∧ page ∣ r.1.val ∧ r.1.val + r.2.val ⌈/⌉ page * page ≤ Std.Usize.max ∧
    r.1.val ≤ x ∧ x < r.1.val + r.2.val ⌈/⌉ page * page

/-- Whole pages, in order and without touching, that start no later than `top`. -/
structure Merged (page top : Nat) (l : List Span) : Prop where
  apart : l.Pairwise fun a b => a.1.val + a.2.val < b.1.val
  each : ∀ r ∈ l, 0 < r.2.val ∧ page ∣ r.1.val ∧ page ∣ r.2.val ∧
    r.1.val + r.2.val ≤ Std.Usize.max ∧ r.1.val ≤ top

/-- Nonempty spans in order are no more than the addresses below their end. -/
theorem few (l : List Span) (e : Nat) (apart : l.Pairwise fun a b => a.1.val + a.2.val ≤ b.1.val)
    (each : ∀ r ∈ l, 0 < r.2.val ∧ r.1.val + r.2.val ≤ e) : l.length ≤ e := by
  induction l using List.reverseRecOn generalizing e with
  | nil => simp
  | append_singleton l r ih =>
    rw [List.pairwise_append] at apart
    have a := each r (by simp)
    have b := ih r.1.val apart.1 fun q m =>
      ⟨(each q (by simp [m])).1,apart.2.2 q m r (by simp)⟩
    simp only [List.length_append,List.length_singleton]
    omega

theorem covered_append (l m : List Span) (x : Nat) :
    Covered (l ++ m) x ↔ Covered l x ∨ Covered m x := by
  simp only [Covered,List.mem_append,or_and_right,exists_or]

theorem covered_one (r : Span) (x : Nat) :
    Covered [r] x ↔ r.1.val ≤ x ∧ x < r.1.val + r.2.val := by simp [Covered]

/-- One more span after the others. -/
theorem Merged.snoc {page top : Nat} {l : List Span} (inv : Merged page top l) (r : Span)
    (le : top ≤ r.1.val) (after : ∀ q ∈ l, q.1.val + q.2.val < r.1.val) (pos : 0 < r.2.val)
    (first : page ∣ r.1.val) (whole : page ∣ r.2.val) (fits : r.1.val + r.2.val ≤ Std.Usize.max) :
    Merged page r.1.val (l ++ [r]) := by
  refine ⟨List.pairwise_append.mpr ⟨inv.apart,by simp,by simpa using after⟩,?_⟩
  intro q m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨a,b,c,d,e⟩ := inv.each q m
    exact ⟨a,b,c,d,e.trans le⟩
  · obtain rfl : q = r := by simpa using m
    exact ⟨pos,first,whole,fits,Nat.le_refl _⟩

theorem Merged.raise {page top high : Nat} {l : List Span} (inv : Merged page top l) (le : top ≤ high) :
    Merged page high l :=
  ⟨inv.apart,fun r m => by obtain ⟨a,b,c,d,e⟩ := inv.each r m; exact ⟨a,b,c,d,e.trans le⟩⟩

/-- What writing the last span back leaves. -/
def back (v : alloc.vec.Vec Span) (x : Option Span) : alloc.vec.Vec Span :=
  ⟨match x with
    | some x => .from (v.slice.val.set (v.slice.val.length - 1) x) (by rw [List.length_set]; exact v.slice.property)
    | none => v.slice⟩

theorem back_val (v : alloc.vec.Vec Span) (init : List Span) (old new : Span)
    (shape : v.val = init ++ [old]) : (back v (some new)).val = init ++ [new] := by
  have : v.slice.val = init ++ [old] := shape
  simp [back,alloc.vec.Vec.val,this]

theorem back_same (v : alloc.vec.Vec Span) (init : List Span) (old : Span)
    (shape : v.val = init ++ [old]) : back v (some old) = v := by
  have h := (back_val v init old old shape).trans shape.symm
  calc back v (some old) = .from (back v (some old)).val (alloc.vec.Vec.property _) := (alloc.vec.Vec.val_from _ _).symm
    _ = .from v.val (alloc.vec.Vec.property _) := by simp only [h]
    _ = v := alloc.vec.Vec.val_from _ _

theorem push_run (v : alloc.vec.Vec Span) (r : Span) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v r = ok w ∧ w.val = v.val ++ [r] :=
  Straight.result (alloc.vec.Vec.push_spec v r room)

theorem merge (v : alloc.vec.Vec Span) (r : Span) (p : Page) (top : Nat) (le : top ≤ r.1.val)
    (inv : Merged p.size top v.val) :
    ∃ w, pages.merge_page_range v r p = ok w ∧ Merged p.size r.1.val w.val ∧
      ∀ x, Covered w.val x ↔ Covered v.val x ∨ Wanted p.size r x := by
  obtain ⟨start,len⟩ := r
  dsimp only at le ⊢
  have pos := p.pos
  have same : Merged p.size start.val v.val := inv.raise le
  have keep (h : ∀ x, ¬ Wanted p.size (start,len) x) :
      ∃ w, ok v = ok w ∧ Merged p.size start.val w.val ∧
        ∀ x, Covered w.val x ↔ Covered v.val x ∨ Wanted p.size (start,len) x :=
    ⟨v,rfl,same,fun x => by simp [h x]⟩
  unfold pages.merge_page_range
  change ∃ w, (if len = 0#usize then ok v else _) = ok w ∧ _
  by_cases zero : len = 0#usize
  · rw [ite_eq_left zero]
    exact keep fun x h => h.1 (by simp [zero])
  rw [ite_eq_right zero]
  have full : len.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨m,e1,mv⟩ : ∃ m : Std.Usize, core.num.nonzero.RemUsizeNonZeroUsize.rem start p = ok m ∧
      m.val = start.val % p.size :=
    Straight.result (Std.Usize.rem_spec start (y := p.inner.val) p.inner.property)
  simp only [e1,bind_ok,bind_tc_ok]
  by_cases off : m = 0#usize
  swap
  · rw [ite_eq_left (by simpa using off)]
    exact keep fun x h => off (UScalar.eq_of_val_eq (by rw [mv]; simpa using Nat.mod_eq_zero_of_dvd h.2.1))
  rw [ite_eq_right (by simp [off])]
  have aligned : p.size ∣ start.val := Nat.dvd_of_mod_eq_zero (by rw [← mv,off]; rfl)
  obtain ⟨q,e2,qv⟩ : ∃ q : Std.Usize, core.num.Usize.div_ceil len p.inner.val = ok q ∧
      q.val = len.val ⌈/⌉ p.size :=
    Straight.result (core.num.Usize.div_ceil.spec len p.inner.val p.inner.property)
  obtain ⟨q',e2',lower,_⟩ : ∃ q' : Std.Usize, core.num.Usize.div_ceil len p.inner.val = ok q' ∧
      len.val ≤ q'.val * p.size ∧ q'.val * p.size < len.val + p.size :=
    Straight.result (UScalar.div_ceil.spec_bounds len p.inner.val p.inner.property)
  obtain rfl : q' = q := by
    have := e2'.symm.trans e2
    simpa using this
  simp only [core.num.nonzero.NonZero.get,bind_ok,bind_tc_ok,e2,lift]
  have first := Std.Usize.checked_mul_bv_spec q' p.inner.val
  cases c1 : Std.Usize.checked_mul q' p.inner.val with
  | none =>
    rw [c1] at first
    simp only [core.option.Option.and_then,bind_ok,bind_tc_ok]
    refine keep fun x h => ?_
    have := h.2.2.1
    rw [← qv] at this
    have first : Std.Usize.max < q'.val * p.size := by simpa [Page.size] using first
    omega
  | some bytes =>
    rw [c1] at first
    have bv : bytes.val = q'.val * p.size := first.2.1
    simp only [core.option.Option.and_then,bind_ok,bind_tc_ok,
      pages.merge_page_range.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once]
    have second := Std.Usize.checked_add_bv_spec start bytes
    cases c2 : Std.Usize.checked_add start bytes with
    | none =>
      rw [c2] at second
      refine keep fun x h => ?_
      have := h.2.2.1
      rw [← qv,← bv] at this
      dsimp only at this
      have second : Std.Usize.max < start.val + bytes.val := by simpa using second
      omega
    | some stop =>
      rw [c2] at second
      have sv : stop.val = start.val + bytes.val := second.2.1
      have fits : stop.val ≤ Std.Usize.max := by have := stop.hBounds; scalar_tac
      have whole : p.size ∣ bytes.val := bv ▸ Nat.dvd_mul_left _ _
      have wanted (x : Nat) : Wanted p.size (start,len) x ↔ start.val ≤ x ∧ x < stop.val := by
        simp only [Wanted,← qv,← bv,← sv]
        exact ⟨fun h => h.2.2.2,fun h => ⟨full,aligned,fits,h⟩⟩
      simp only [wanted]
      obtain ⟨n,e3,e3',nv⟩ := Straight.minusSize stop start (by omega)
      have pushed (after : ∀ q ∈ v.val, q.1.val + q.2.val < start.val) :
          ∃ w, alloc.vec.Vec.push v ((start,n) : Span) = ok w ∧ Merged p.size start.val w.val ∧
            ∀ x, Covered w.val x ↔ Covered v.val x ∨ start.val ≤ x ∧ x < stop.val := by
        have room := few v.val start.val (inv.apart.imp fun h => h.le)
          fun q m => ⟨(inv.each q m).1,(after q m).le⟩
        obtain ⟨w,e4,wv⟩ := push_run v (start,n) (by omega)
        refine ⟨w,e4,?_,?_⟩
        · rw [wv]
          exact same.snoc (start,n) (Nat.le_refl _) after (by dsimp only; omega) aligned
            (by dsimp only; rw [nv,sv,Nat.add_sub_cancel_left]; exact whole) (by dsimp only; omega)
        · intro x
          rw [wv,covered_append,covered_one]
          dsimp only
          rw [nv,Nat.add_sub_cancel' (by omega)]
      simp only [alloc.vec.Vec.deref_mut,core.slice.Slice.last_mut,bind_ok,bind_tc_ok,uncurry]
      rcases List.eq_nil_or_concat v.val with empty | ⟨init,last,shape⟩
      · have l : v.slice.val.getLast? = none := by
          change v.val.getLast? = none
          rw [empty]; rfl
        simp only [l,e3,e3',lift,bind_ok,bind_tc_ok]
        exact pushed (by simp [empty])
      · rw [List.concat_eq_append] at shape
        have l : v.slice.val.getLast? = some last := by
          change v.val.getLast? = some last
          rw [shape]; simp
        obtain ⟨base,count⟩ := last
        obtain ⟨cpos,ba,ca,cf,bt⟩ := inv.each (base,count) (by simp [shape])
        dsimp only at cpos ba ca cf bt
        obtain ⟨u,e4,e4',uv⟩ := Straight.plusSize base count cf
        have high : (core.cmp.impls.OrdUsize.max stop u).val = max stop.val u.val := by
          simp only [core.cmp.impls.OrdUsize.max]
          split <;> scalar_tac
        obtain ⟨k,e5,e5',kv⟩ := Straight.minusSize (core.cmp.impls.OrdUsize.max stop u) base (by omega)
        have kv : base.val + k.val = max stop.val u.val := by omega
        have parts := inv.apart
        rw [shape,List.pairwise_append] at parts
        have before : ∀ q ∈ init, q.1.val + q.2.val < base.val := fun q m => parts.2.2 q m (base,count) (by simp)
        simp only [l,uncurry,e3,e3',e4,e4',e5,e5',lift,bind_ok,bind_tc_ok]
        change ∃ w, (if start ≤ u then ok (back v (some (base,k)))
          else alloc.vec.Vec.push (back v (some (base,count))) ((start,n) : Span)) = ok w ∧ _
        rw [back_same v init (base,count) shape]
        by_cases meet : start ≤ u
        swap
        · rw [ite_eq_right meet]
          refine pushed fun q m => ?_
          have meet : u.val < start.val := by scalar_tac
          rw [shape] at m
          rcases List.mem_append.mp m with m | m
          · have := before q m
            omega
          · obtain rfl : q = (base,count) := by simpa using m
            dsimp only; omega
        · rw [ite_eq_left meet]
          have meet : start.val ≤ u.val := by scalar_tac
          have shape' := back_val v init (base,count) (base,k) shape
          have old : Merged p.size base.val init :=
            ⟨parts.1,fun q m => by
              obtain ⟨a,b,c,d,_⟩ := inv.each q (by simp [shape,m])
              exact ⟨a,b,c,d,by have := before q m; omega⟩⟩
          have div : p.size ∣ base.val + k.val := by
            rw [kv]
            rcases Nat.le_total stop.val u.val with h | h
            · rw [Nat.max_eq_right h,uv]; exact Nat.dvd_add ba ca
            · rw [Nat.max_eq_left h,sv]; exact Nat.dvd_add aligned whole
          refine ⟨back v (some (base,k)),rfl,?_,?_⟩
          · rw [shape']
            exact (old.snoc (base,k) (Nat.le_refl _) before (by dsimp only; omega) ba
              ((Nat.dvd_add_right ba).mp div) (by dsimp only; have := u.hBounds; scalar_tac)).raise (bt.trans le)
          · intro x
            rw [shape',shape,covered_append,covered_append,covered_one,covered_one]
            dsimp only
            rw [kv,or_assoc]
            refine or_congr_right ?_
            omega

/-- Merging every range of a sorted list. -/
theorem merge_all (p : Page) {i : alloc.vec.into_iter.IntoIter Span} {l : List Span}
    (h : (IteratorVecIntoIter Span).Yields i l) (sorted : l.Pairwise fun a b => a.1.val ≤ b.1.val)
    (v : alloc.vec.Vec Span) (top : Nat) (inv : Merged p.size top v.val) (le : ∀ r ∈ l, top ≤ r.1.val) :
    ∃ w top, pages.input_discard_chunks_loop i p v = ok w ∧ Merged p.size top w.val ∧
      ∀ x, Covered w.val x ↔ Covered v.val x ∨ ∃ r ∈ l, Wanted p.size r x := by
  induction h generalizing v top with
  | nil stop =>
    refine ⟨v,top,?_,inv,by simp⟩
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold pages.input_discard_chunks_loop
    rw [loop.eq_def]
    simp only [pages.input_discard_chunks_loop.body,stop,bind_ok,bind_tc_ok,uncurry]
  | @cons s t r rest step _ ih =>
    have step : alloc.vec.into_iter.IteratorIntoIter.next s = _ := step
    rw [List.pairwise_cons] at sorted
    obtain ⟨w,e,inv',cover⟩ := merge v r p top (le r (by simp)) inv
    obtain ⟨z,top',run,inv'',cover'⟩ := ih sorted.2 w r.1.val inv' sorted.1
    refine ⟨z,top',?_,inv'',fun x => ?_⟩
    · unfold pages.input_discard_chunks_loop at run ⊢
      rw [loop.eq_def]
      simp only [pages.input_discard_chunks_loop.body,step,e,bind_ok,bind_tc_ok,uncurry]
      exact run
    · rw [cover',cover,or_assoc]
      simp

theorem Tiles.facts {b a : Nat} {l : List Span} (h : Tiles b a l) :
    a ≤ b ∧ (l.Pairwise fun c d => c.1.val + c.2.val ≤ d.1.val) ∧ (∀ x, Covered l x ↔ a ≤ x ∧ x < b) ∧
      ∀ c ∈ l, a ≤ c.1.val ∧ 0 < c.2.val ∧ c.2.val ≤ 2^25 ∧ c.1.val + c.2.val ≤ b ∧
        ∀ d, d ∣ a → d ∣ b → d ∣ 2^25 → d ∣ c.1.val ∧ d ∣ c.2.val := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,.nil,fun x => by simp [Covered],by simp⟩
  | @cons a c rest first more size tail ih =>
    obtain ⟨le,apart,cover,each⟩ := ih
    refine ⟨more.le,List.pairwise_cons.mpr ⟨fun d m => by have := (each d m).1; omega,apart⟩,?_,?_⟩
    · intro x
      rw [← List.singleton_append,covered_append,covered_one,cover]
      omega
    · intro d m
      have div : ∀ e, e ∣ a → e ∣ b → e ∣ 2^25 → e ∣ c.2.val := fun e ea eb ec => by
        rw [size]
        rcases Nat.le_total (2^25) (b - a) with h | h
        · rwa [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h]; exact Nat.dvd_sub eb ea
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨first.ge,by omega,by omega,by omega,fun e ea eb ec => ⟨first ▸ ea,div e ea eb ec⟩⟩
      · obtain ⟨p,q,r,s,t⟩ := each d m
        exact ⟨by omega,q,r,s,fun e ea eb ec => t e (Nat.dvd_add ea (div e ea eb ec)) eb ec⟩

/-- What one merged range becomes. -/
abbrev Split (r : Span) (l : List Span) : Prop := Tiles (r.1.val + r.2.val) r.1.val l

theorem joined {page top : Nat} {l : List Span} {ls : List (List Span)} (inv : Merged page top l)
    (h : List.Forall₂ Split l ls) :
    (ls.flatten.Pairwise fun c d => c.1.val + c.2.val ≤ d.1.val) ∧ (∀ x, Covered ls.flatten x ↔ Covered l x) ∧
      ∀ c ∈ ls.flatten, 0 < c.2.val ∧ c.2.val ≤ 2^25 ∧ c.1.val + c.2.val ≤ Std.Usize.max ∧
        (∃ r ∈ l, r.1.val ≤ c.1.val) ∧ (page ∣ 2^25 → page ∣ c.1.val ∧ page ∣ c.2.val) := by
  induction h with
  | nil => simp
  | @cons r cs l ls head _ ih =>
    obtain ⟨_,a,c,e⟩ := Tiles.facts head
    have parts := List.pairwise_cons.mp inv.apart
    obtain ⟨a',c',e'⟩ := ih ⟨parts.2,fun q m => inv.each q (List.mem_cons_of_mem _ m)⟩
    obtain ⟨_,d1,d2,fits,_⟩ := inv.each r (by simp)
    rw [List.flatten_cons]
    refine ⟨List.pairwise_append.mpr ⟨a,a',fun x m y n => ?_⟩,fun x => ?_,fun x m => ?_⟩
    · obtain ⟨q,qm,ql⟩ := (e' y n).2.2.2.1
      have := parts.1 q qm
      have := (e x m).2.2.2.1
      omega
    · rw [covered_append,c,c',← List.singleton_append (l := l),covered_append,covered_one]
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨p,q,s,t,u⟩ := e x m
        exact ⟨q,s,by omega,⟨r,by simp,p⟩,u page d1 (Nat.dvd_add d1 d2)⟩
      · obtain ⟨p,q,s,⟨z,zm,zl⟩,u⟩ := e' x m
        exact ⟨p,q,s,⟨z,List.mem_cons_of_mem _ zm,zl⟩,u⟩

theorem sorts : core.slice.Slice.KeyOrder
    pages.input_discard_chunks.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairUsizeUsizeUsize
    core.cmp.OrdUsize () (fun a b : Span => decide (a.1.val < b.1.val)) := by
  refine ⟨⟨fun r => r.1,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdUsize.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- For a page size that is a power of two, the advised chunks are in order and do not overlap, hold
exactly the pages under the ranges worth advising, and are at most 32 MiB. Each is whole pages, unless
a page is larger than that. -/
theorem advised (ranges : alloc.vec.Vec Span) (page : Std.Usize) (power : page.val.isPowerOfTwo) :
    ∃ out, pages.input_discard_chunks ranges page = ok out ∧
      (∀ x, Covered out.val x ↔ ∃ r ∈ ranges.val, Wanted page.val r x) ∧
      (out.val.Pairwise fun c d => c.1.val + c.2.val ≤ d.1.val) ∧
      ∀ c ∈ out.val, 0 < c.2.val ∧ c.2.val ≤ 2^25 ∧ (page.val ∣ 2^25 → page.val ∣ c.1.val ∧ page.val ∣ c.2.val) := by
  have nz : page.val ≠ 0 := by
    obtain ⟨k,h⟩ := power
    rw [h]; exact (Nat.two_pow_pos k).ne'
  let p : Page := ⟨⟨page,nz⟩⟩
  obtain ⟨s,e1,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ ranges.slice () _ sorts)
  have order : s.val.Pairwise fun a b => a.1.val ≤ b.1.val := order.imp fun h => by simpa using h
  let v : alloc.vec.Vec Span := ⟨s⟩
  obtain ⟨m,top,e2,inv,cover⟩ := merge_all p (Iterator.Yields.ofVec v) order
    (alloc.vec.Vec.with_capacity Span (alloc.vec.Vec.len v)) 0 ⟨by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity]⟩ (fun _ _ => Nat.zero_le _)
  obtain ⟨ls,all,yields⟩ := YieldLoop.flatMap
    (into := core.iter.traits.collect.IntoIterator.Blanket pieces)
    (fn := P.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeMapStepByRangeUsizeclosure)
    Split pages.discard_chunks (Iterator.Yields.ofVec m) (fun r mem => by
      obtain ⟨j,ys,run,yields,tiles⟩ := split r (inv.each r mem).2.2.2.1
      refine ⟨j,j,ys,?_,rfl,yields,tiles⟩
      simp only [P.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeMapStepByRangeUsizeclosure.call_mut,run,
        bind_ok,bind_tc_ok])
  obtain ⟨apart,same,each⟩ := joined inv all
  obtain ⟨out,e3,ov⟩ := yields.collect (few _ _ apart fun c m => ⟨(each c m).1,(each c m).2.2.1⟩)
  refine ⟨out,?_,fun x => ?_,ov ▸ apart,fun c mem => ?_⟩
  · have keep : pages.input_discard_chunks.closure.Insts.CoreOpsFunctionFnOnceTupleShared0NonZeroUsizeNonZeroUsizeInnerBool.call_once
        () p = ok true := by
      obtain ⟨b,e,h⟩ := Straight.result (UScalar.is_power_of_two.spec page)
      have : b = true := by simpa [power] using h
      exact this ▸ e
    unfold pages.input_discard_chunks
    simp only [core.num.nonzero.NonZero.new,nz,↓reduceDIte,Option.map,bind_ok,bind_tc_ok,uncurry,
      core.option.Option.filter,keep,↓reduceIte,lift,alloc.vec.Vec.deref_mut,e1,
      alloc.vec.IntoIteratorVec.into_iter]
    have keep : pages.input_discard_chunks.closure.Insts.CoreOpsFunctionFnOnceTupleShared0NonZeroUsizeNonZeroUsizeInnerBool.call_once
        () ⟨⟨page,nz⟩⟩ = ok true := keep
    have e2 : pages.input_discard_chunks_loop ⟨s⟩ ⟨⟨page,nz⟩⟩
        (alloc.vec.Vec.with_capacity Span (alloc.vec.Vec.len ⟨s⟩)) = ok m := e2
    simp only [keep,↓reduceIte,e2,bind_ok,bind_tc_ok,Iterator.flat_map.default]
    refine (bind_ok _ _).trans ?_
    simp only [e2,bind_ok,bind_tc_ok]
    exact (bind_ok _ _).trans e3
  · have none : ¬ Covered (alloc.vec.Vec.with_capacity Span (alloc.vec.Vec.len v)).val x := by
      simp [Covered,alloc.vec.Vec.with_capacity]
    rw [ov,same,cover]
    simp only [none,false_or]
    exact exists_congr fun r => and_congr_left fun _ => perm.mem_iff
  · rw [ov] at mem
    obtain ⟨a,b,_,_,d⟩ := each c mem
    exact ⟨a,b,d⟩

#print axioms merge
#print axioms advised

end AdviceRanges

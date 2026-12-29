import ResourceKept

/-! The tree that the merge gives to `tree::write`: its resources are the kept ones, in order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs ResourceKeys ResourceKept
namespace ResourceNested
set_option linter.unusedSimpArgs false

variable {pieces : Slice merge.Piece} {kept : Slice merge.Kept}

/-- The leaf of a kept resource. -/
def Is (pieces : List merge.Piece) (k : merge.Kept) (l : tree.Leaf) : Prop := ∃ p, pieces[k.first.val]? = some p ∧
  l.language = p.language ∧ l.codepage = p.codepage ∧ l.data.val = (match k.joined with | some b => b.val | none => p.data.val)

/-- `row` has the names and the leaf of `k`. -/
def Row (pieces : List merge.Piece) (k : merge.Kept) (row : names.Name × names.Name × tree.Leaf) : Prop :=
  Is pieces k row.2.2 ∧ ∃ p, pieces[k.first.val]? = some p ∧ row.1 = p.typ ∧ row.2.1 = p.name

theorem leaf_run {k : merge.Kept} {l : tree.Leaf} (h : merge.leaf pieces k = ok l) : Is pieces.val k l := by
  unfold merge.leaf at h
  obtain ⟨p,hp,h⟩ := got h
  refine ⟨p,indexed hp,?_⟩
  cases hk : k.joined <;> rw [hk] at h <;> simp at h <;> subst h <;> simp [alloc.vec.Vec.deref]

/-- `[a,b)` of a list. -/
def span (xs : List α) (a b : Nat) : List α := (xs.drop a).take (b-a)

theorem span_nil {xs : List α} {a : Nat} : span xs a a = [] := by simp [span]

theorem span_next {xs : List α} {a b : Nat} {x : α} (h : xs[b]? = some x) (le : a ≤ b) : span xs a (b+1) = span xs a b ++ [x] := by
  unfold span
  rw [show b+1-a = (b-a)+1 by omega,List.take_add_one,List.getElem?_drop,show a+(b-a) = b by omega,h]
  rfl

theorem span_split {xs : List α} {a b c : Nat} (l : a ≤ b) (r : b ≤ c) : span xs a c = span xs a b ++ span xs b c := by
  unfold span
  rw [show c-a = (b-a)+(c-b) by omega,List.take_add,List.drop_drop,show a+(b-a) = b by omega]

theorem span_mem {xs : List α} {a b : Nat} {x : α} (h : x ∈ span xs a b) : ∃ i, a ≤ i ∧ i < b ∧ xs[i]? = some x := by
  unfold span at h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at hi
  split at hi
  · rw [List.getElem?_drop] at hi; exact ⟨a+i,by omega,by omega,hi⟩
  · cases hi

private theorem leaves_loop (a b : Std.Usize) (n : Nat) : ∀ (i : Std.Usize) (ls ls' : alloc.vec.Vec tree.Leaf), b.val-i.val = n → a.val ≤ i.val → i.val ≤ b.val →
    List.Forall₂ (Is pieces.val) (span kept.val a.val i.val) ls.val → merge.leaves_loop ⟨i,b⟩ pieces kept ls = ok ls' →
    List.Forall₂ (Is pieces.val) (span kept.val a.val b.val) ls'.val := by
  induction n with
  | zero =>
    intro i ls ls' left ge le all h
    unfold merge.leaves_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [merge.leaves_loop.body,next_none i b (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only at h
    subst h
    rwa [show i.val = b.val by omega] at all
  | succ n ih =>
    intro i ls ls' left ge le all h
    unfold merge.leaves_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i b (by omega)
    simp only [merge.leaves_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨k,hk,run⟩ := got run
    obtain ⟨l,hl,run⟩ := got run
    obtain ⟨ls1,push,run⟩ := got run
    simp only [ok.injEq] at run
    subst run
    refine ih j ls1 ls' (by omega) (by omega) (by omega) ?_ h
    rw [jv,span_next (indexed hk) ge,pushed push]
    exact List.rel_append all (.cons (leaf_run hl) .nil)

theorem leaves_run {a b : Std.Usize} {ls : alloc.vec.Vec tree.Leaf} (le : a.val ≤ b.val) (h : merge.leaves pieces kept a b = ok ls) :
    List.Forall₂ (Is pieces.val) (span kept.val a.val b.val) ls.val := by
  unfold merge.leaves at h
  obtain ⟨_,_,h⟩ := got h
  exact leaves_loop a b _ a _ ls rfl (by omega) le (by rw [span_nil]; simp [alloc.vec.Vec.with_capacity]) h

/-- What the merge compares to find the end of a type or name. -/
def head (named : Bool) (p : merge.Piece) : List (List Nat) := if named then [rank p.typ,rank p.name] else [rank p.typ]

def headAt (pieces : List merge.Piece) (named : Bool) (k : merge.Kept) : List (List Nat) := ((pieces[k.first.val]?).map (head named)).getD []

theorem head_at {named : Bool} {k : merge.Kept} {p : merge.Piece} (h : pieces.val[k.first.val]? = some p) : headAt pieces.val named k = head named p := by
  simp [headAt,h]

theorem alike_run (a b : merge.Piece) (named : Bool) : ∃ r, merge.alike a b named = ok r ∧ (r = true ↔ head named a = head named b) := by
  unfold merge.alike
  obtain ⟨o,run,tells⟩ := by_name_says a.typ b.typ
  obtain ⟨o',run',tells'⟩ := by_name_says a.name b.name
  simp only [run,run',bind_ok,head]
  cases o <;> simp only [Says] at tells <;> cases named <;> simp
  · exact ne_of_lt tells
  · exact fun h => absurd h (ne_of_lt tells)
  · exact tells
  · cases o' <;> simp only [Says] at tells' <;> simp [tells]
    · exact ne_of_lt tells'
    · exact tells'
    · exact (ne_of_lt tells').symm
  · exact (ne_of_lt tells).symm
  · exact fun h => absurd h (ne_of_lt tells).symm

private theorem run_loop {p : merge.Piece} {named : Bool} {a : Nat} (n : Nat) : ∀ (e e' : Std.Usize), kept.val.length-e.val = n → a < e.val → e.val ≤ kept.val.length →
    (∀ i k, a ≤ i → i < e.val → kept.val[i]? = some k → headAt pieces.val named k = head named p) →
    merge.run_loop pieces kept named p.typ p.name p.language p.data p.codepage p.source e = ok e' →
    a < e'.val ∧ e'.val ≤ kept.val.length ∧ (∀ i k, a ≤ i → i < e'.val → kept.val[i]? = some k → headAt pieces.val named k = head named p) ∧
      ∀ k, kept.val[e'.val]? = some k → headAt pieces.val named k ≠ head named p := by
  induction n with
  | zero =>
    intro e e' left gt le all h
    unfold merge.run_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.run_loop.body at run
    simp only [] at run
    rw [ite_eq_right (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)] at run
    simp only [ok.injEq] at run
    subst run
    simp only at h
    subst h
    exact ⟨gt,le,all,fun k hk => by rw [List.getElem?_eq_none (by omega)] at hk; cases hk⟩
  | succ n ih =>
    intro e e' left gt le all h
    unfold merge.run_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.run_loop.body at run
    simp only [] at run
    rw [ite_eq_left (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)] at run
    obtain ⟨k,hk,run⟩ := got run
    obtain ⟨q,hq,run⟩ := got run
    obtain ⟨r,same,is⟩ := alike_run p q named
    have same : merge.alike { typ := p.typ, «name» := p.name, language := p.language, data := p.data, codepage := p.codepage, source := p.source } q named = ok r := same
    simp only [same,bind_ok] at run
    cases r with
    | false =>
      simp at run
      subst run
      simp only at h
      subst h
      refine ⟨gt,le,all,fun k' hk' => ?_⟩
      rw [indexed hk] at hk'
      cases hk'
      rw [head_at (indexed hq)]
      exact fun eq => by simp at is; exact is eq.symm
    | true =>
      simp only [ite_true] at run
      obtain ⟨e1,add,run⟩ := got run
      obtain ⟨j,add',wadd,jv⟩ := Straight.plusSize e 1#usize (by have := kept.property; scalar_tac)
      simp only [add',wadd,lift,ok.injEq] at add run
      subst add run
      have jv : j.val = e.val+1 := by simpa using jv
      refine ih j e' (by omega) (by omega) (by omega) (fun i k' ge lt hk' => ?_) h
      by_cases old : i < e.val
      · exact all i k' ge old hk'
      · obtain rfl : i = e.val := by omega
        rw [indexed hk] at hk'
        cases hk'
        rw [head_at (indexed hq)]
        exact (is.mp rfl).symm

/-- The run from `a` ends at `e'`. -/
theorem run_run {a e : Std.Usize} {named : Bool} (h : merge.run pieces kept a named = ok e) : ∃ k p, kept.val[a.val]? = some k ∧ pieces.val[k.first.val]? = some p ∧
    a.val < e.val ∧ e.val ≤ kept.val.length ∧ (∀ i k, a.val ≤ i → i < e.val → kept.val[i]? = some k → headAt pieces.val named k = head named p) ∧
      ∀ k, kept.val[e.val]? = some k → headAt pieces.val named k ≠ head named p := by
  unfold merge.run at h
  obtain ⟨k,hk,h⟩ := got h
  obtain ⟨p,hp,h⟩ := got h
  obtain ⟨e1,add,h⟩ := got h
  have hk := indexed hk
  have hp := indexed hp
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨j,add',wadd,jv⟩ := Straight.plusSize a 1#usize (by have := kept.property; scalar_tac)
  simp only [add',wadd,lift,ok.injEq] at add
  subst add
  have jv : j.val = a.val+1 := by simpa using jv
  refine ⟨k,p,hk,hp,run_loop _ j e rfl (by omega) (by omega) (fun i k' ge lt' hk' => ?_) h⟩
  obtain rfl : i = a.val := by omega
  rw [hk] at hk'
  cases hk'
  exact head_at hp

/-! ## Names and types -/

private theorem forall_mem {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : (∀ x ∈ xs, ∀ y, R x y → S x y) → List.Forall₂ S xs ys := by
  induction h with
  | nil => exact fun _ => .nil
  | cons one _ ih => exact fun f => .cons (f _ (by simp) _ one) (ih fun x hx => f x (by simp [hx]))

/-- The kept resources are in order, and each is a piece. -/
structure Ordered (pieces : List merge.Piece) (kept : List merge.Kept) : Prop where
  inside : ∀ k ∈ kept, ∃ p, pieces[k.first.val]? = some p
  rising : kept.Pairwise fun k l => keyAt pieces k.first < keyAt pieces l.first

theorem Ordered.less {ps : List merge.Piece} {ks : List merge.Kept} (h : Ordered ps ks) {i j : Nat} {k l : merge.Kept} {p q : merge.Piece} (lt : i < j)
    (hk : ks[i]? = some k) (hl : ks[j]? = some l) (hp : ps[k.first.val]? = some p) (hq : ps[l.first.val]? = some q) : key p < key q := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hl
  have := List.pairwise_iff_getElem.mp h.rising i j li lj lt
  rwa [key_at hp,key_at hq] at this

theorem typ_le {p q : merge.Piece} (h : key p < key q) : rank p.typ ≤ rank q.typ := by
  rcases List.cons_lt_cons_iff.mp h with h | ⟨h,_⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem name_le {p q : merge.Piece} (h : key p < key q) (same : rank p.typ = rank q.typ) : rank p.name ≤ rank q.name := by
  unfold key at h
  rw [same] at h
  rcases List.cons_lt_cons_iff.mp h with h | ⟨_,h⟩
  · exact absurd h (lt_irrefl _)
  rcases List.cons_lt_cons_iff.mp h with h | ⟨h,_⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem language_lt {p q : merge.Piece} (h : key p < key q) (same : rank p.typ = rank q.typ) (same' : rank p.name = rank q.name) : p.language.val < q.language.val := by
  unfold key at h
  rw [same,same'] at h
  rcases List.cons_lt_cons_iff.mp h with h | ⟨_,h⟩
  · exact absurd h (lt_irrefl _)
  rcases List.cons_lt_cons_iff.mp h with h | ⟨_,h⟩
  · exact absurd h (lt_irrefl _)
  rcases List.cons_lt_cons_iff.mp h with h | ⟨_,h⟩
  · rcases List.cons_lt_cons_iff.mp h with h | ⟨_,h⟩
    · exact h
    · exact absurd h (List.not_lt_nil _)
  · exact absurd h (List.not_lt_nil _)

/-- What the names of a type hold, in order. -/
def under (ns : List tree.Named) : List (names.Name × tree.Leaf) := ns.flatMap fun n => n.leaves.val.map (n.name,·)

/-- The languages of each name rise, and so do the names. -/
structure Rises (ns : List tree.Named) : Prop where
  names : ns.Pairwise fun a b => rank a.name < rank b.name
  languages : ∀ n ∈ ns, n.leaves.val.Pairwise fun a b => a.language.val < b.language.val

def Below (pieces : List merge.Piece) (k : merge.Kept) (x : names.Name × tree.Leaf) : Prop := Is pieces k x.2 ∧ ∃ p, pieces[k.first.val]? = some p ∧ x.1 = p.name

theorem leaves_rise {a b : Nat} {ls : List tree.Leaf} {p : merge.Piece} (o : Ordered pieces.val kept.val) (all : List.Forall₂ (Is pieces.val) (span kept.val a b) ls)
    (same : ∀ i k, a ≤ i → i < b → kept.val[i]? = some k → headAt pieces.val true k = head true p) : ls.Pairwise fun a b => a.language.val < b.language.val := by
  have len := all.length_eq
  refine List.pairwise_iff_getElem.mpr fun i j li lj lt => ?_
  have at_ : ∀ (i : Nat) (h : i < ls.length), ∃ k q, a+i < b ∧ kept.val[a+i]? = some k ∧ pieces.val[k.first.val]? = some q ∧ ls[i].language = q.language := by
    intro i h
    have h' : i < (span kept.val a b).length := by omega
    obtain ⟨q,hq,lang,_⟩ := all.get h' h
    refine ⟨(span kept.val a b)[i],q,?_,?_,hq,lang⟩
    · unfold span at h'; rw [List.length_take] at h'; omega
    · have := List.getElem?_eq_getElem h'
      conv at this => lhs; unfold span
      rw [List.getElem?_take,ite_eq_left (by unfold span at h'; rw [List.length_take] at h'; omega),List.getElem?_drop] at this
      exact this
  obtain ⟨k,q,bk,hk,hq,ek⟩ := at_ i li
  obtain ⟨l,r,bl,hl,hr,el⟩ := at_ j lj
  have sk := same _ k (by omega) bk hk
  have sl := same _ l (by omega) bl hl
  rw [head_at hq] at sk
  rw [head_at hr] at sl
  have eq := sk.trans sl.symm
  simp only [head,ite_true,List.cons.injEq,and_true] at eq
  rw [ek,el]
  exact language_lt (o.less (by omega) hk hl hq hr) eq.1 eq.2

private theorem names_loop (o : Ordered pieces.val kept.val) (a b : Std.Usize) (t : merge.Piece) (le : b.val ≤ kept.val.length)
    (same : ∀ i k, a.val ≤ i → i < b.val → kept.val[i]? = some k → headAt pieces.val false k = head false t) (stop : ∀ k, kept.val[b.val]? = some k → headAt pieces.val false k ≠ head false t)
    (n : Nat) : ∀ (i : Std.Usize) (ns ns' : alloc.vec.Vec tree.Named), b.val-i.val ≤ n → a.val ≤ i.val → i.val ≤ b.val →
    List.Forall₂ (Below pieces.val) (span kept.val a.val i.val) (under ns.val) → Rises ns.val →
    (i.val < b.val → ∀ x ∈ ns.val, ∀ k p, kept.val[i.val]? = some k → pieces.val[k.first.val]? = some p → rank x.name < rank p.name) →
    (∀ x ∈ ns.val, x.leaves.val ≠ []) →
    merge.names_loop pieces kept b ns i = ok ns' → List.Forall₂ (Below pieces.val) (span kept.val a.val b.val) (under ns'.val) ∧ Rises ns'.val ∧ ∀ x ∈ ns'.val, x.leaves.val ≠ [] := by
  induction n with
  | zero =>
    intro i ns ns' left ge upto all rises _ full h
    unfold merge.names_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.names_loop.body at run
    simp only [] at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv]; omega)] at run
    simp only [ok.injEq] at run
    subst run
    simp only at h
    subst h
    exact ⟨by rwa [show i.val = b.val by omega] at all,rises,full⟩
  | succ n ih =>
    intro i ns ns' left ge upto all rises above full h
    unfold merge.names_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.names_loop.body at run
    simp only [] at run
    by_cases more : i.val < b.val
    · rw [ite_eq_left (by simp only [UScalar.lt_equiv]; omega)] at run
      obtain ⟨e,re,run⟩ := got run
      obtain ⟨_,_,run⟩ := got run
      obtain ⟨k,hk,run⟩ := got run
      obtain ⟨p,hp,run⟩ := got run
      obtain ⟨ls,rl,run⟩ := got run
      obtain ⟨ns1,push,run⟩ := got run
      simp only [ok.injEq] at run
      subst run
      obtain ⟨k',p',hk',hp',lt,_,alike,ends⟩ := run_run re
      rw [indexed hk] at hk'
      cases hk'
      rw [indexed hp] at hp'
      cases hp'
      have hk := indexed hk
      have hp := indexed hp
      have mine := same _ k ge more hk
      rw [head_at hp] at mine
      -- The run stops where the type does.
      have eb : e.val ≤ b.val := by
        by_contra gt
        have lb : b.val < kept.val.length := by omega
        have hb := List.getElem?_eq_getElem lb
        obtain ⟨q,hq⟩ := o.inside _ (List.getElem_mem lb)
        have := alike _ _ (by omega) (by omega) hb
        rw [head_at hq] at this
        refine stop _ hb ?_
        rw [head_at hq,← mine]
        simp only [head,ite_true,List.cons.injEq,and_true,Bool.false_eq_true,ite_false] at this ⊢
        exact this.1
      have leaves := leaves_run (by omega) rl
      refine ih e ns1 ns' (by omega) (by omega) eb ?_ ?_ ?_ (fun x hx => ?_) h
      rotate_right
      · rw [pushed push] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact full x hx
        · rw [List.mem_singleton.mp hx]
          intro nil
          have len := leaves.length_eq
          simp only [nil,List.length_nil,span,List.length_take,List.length_drop] at len
          have := (List.getElem?_eq_some_iff.mp hk).1
          omega
      · rw [span_split ge (by omega : i.val ≤ e.val),pushed push]
        unfold under
        rw [List.flatMap_append]
        refine List.rel_append all ?_
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
        rw [List.forall₂_map_right_iff]
        refine forall_mem leaves fun x hx l is => ⟨is,?_⟩
        obtain ⟨z,g,l',hz⟩ := span_mem hx
        obtain ⟨q,hq,_⟩ := is
        have := alike z x g l' hz
        rw [head_at hq] at this
        simp only [head,ite_true,List.cons.injEq,and_true] at this
        exact ⟨q,hq,(rank_inj this.2).symm⟩
      · rw [pushed push]
        refine ⟨List.pairwise_append.mpr ⟨rises.names,by simp,fun x hx y hy => ?_⟩,fun x hx => ?_⟩
        · rw [List.mem_singleton.mp hy]; exact above more x hx k p hk hp
        · rcases List.mem_append.mp hx with hx | hx
          · exact rises.languages x hx
          · rw [List.mem_singleton.mp hx]; exact leaves_rise o leaves alike
      · intro more' x hx l q hl hq
        have less := o.less lt hk hl hp hq
        have typ := same _ l (by omega) more' hl
        rw [head_at hq,← mine] at typ
        simp only [head,Bool.false_eq_true,ite_false,List.cons.injEq,and_true] at typ
        have next : rank p.name < rank q.name := by
          refine lt_of_le_of_ne (name_le less typ.symm) fun eq => ends l hl ?_
          rw [head_at hq]
          simp only [head,ite_true,typ,eq]
        rw [pushed push] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact lt_trans (above more x hx k p hk hp) next
        · rw [List.mem_singleton.mp hx]; exact next
    · rw [ite_eq_right (by simp only [UScalar.lt_equiv]; omega)] at run
      simp only [ok.injEq] at run
      subst run
      simp only at h
      subst h
      exact ⟨by rwa [show i.val = b.val by omega] at all,rises,full⟩

/-- What the tree holds, in order. -/
def rows (ts : List tree.Typed) : List (names.Name × names.Name × tree.Leaf) := ts.flatMap fun t => (under t.names.val).map (t.name,·)

structure Sorted (ts : List tree.Typed) : Prop where
  types : ts.Pairwise fun a b => rank a.name < rank b.name
  names : ∀ t ∈ ts, Rises t.names.val

/-- No directory is empty. -/
def Filled (ts : List tree.Typed) : Prop := ∀ t ∈ ts, t.names.val ≠ [] ∧ ∀ n ∈ t.names.val, n.leaves.val ≠ []

private theorem types_loop (o : Ordered pieces.val kept.val) (n : Nat) : ∀ (i : Std.Usize) (ts ts' : alloc.vec.Vec tree.Typed), kept.val.length-i.val ≤ n →
    i.val ≤ kept.val.length → List.Forall₂ (Row pieces.val) (span kept.val 0 i.val) (rows ts.val) → Sorted ts.val →
    (∀ x ∈ ts.val, ∀ k p, kept.val[i.val]? = some k → pieces.val[k.first.val]? = some p → rank x.name < rank p.typ) →
    Filled ts.val →
    merge.types_loop pieces kept ts i = ok ts' → List.Forall₂ (Row pieces.val) kept.val (rows ts'.val) ∧ Sorted ts'.val ∧ Filled ts'.val := by
  have whole : span kept.val 0 kept.val.length = kept.val := by simp [span]
  induction n with
  | zero =>
    intro i ts ts' left upto all sorted _ full h
    unfold merge.types_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.types_loop.body at run
    simp only [] at run
    rw [ite_eq_right (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)] at run
    simp only [ok.injEq] at run
    subst run
    simp only at h
    subst h
    exact ⟨by rwa [show i.val = kept.val.length by omega,whole] at all,sorted,full⟩
  | succ n ih =>
    intro i ts ts' left upto all sorted above full h
    unfold merge.types_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.types_loop.body at run
    simp only [] at run
    by_cases more : i.val < kept.val.length
    · rw [ite_eq_left (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)] at run
      obtain ⟨e,re,run⟩ := got run
      obtain ⟨_,_,run⟩ := got run
      obtain ⟨k,hk,run⟩ := got run
      obtain ⟨p,hp,run⟩ := got run
      obtain ⟨ns,rn,run⟩ := got run
      obtain ⟨ts1,push,run⟩ := got run
      simp only [ok.injEq] at run
      subst run
      obtain ⟨k',p',hk',hp',lt,le,alike,ends⟩ := run_run re
      rw [indexed hk] at hk'
      cases hk'
      rw [indexed hp] at hp'
      cases hp'
      have hk := indexed hk
      have hp := indexed hp
      obtain ⟨below,rises,leafy⟩ := names_loop o i e p le alike ends _ i (alloc.vec.Vec.new _) ns (Nat.le_refl _) (Nat.le_refl _) (by omega)
        (by rw [span_nil]; simp [under]) ⟨by simp,by simp⟩ (fun _ x hx => by simp at hx) (by simp) rn
      refine ih e ts1 ts' (by omega) le ?_ ?_ ?_ (fun x hx => ?_) h
      rotate_right
      · rw [pushed push] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact full x hx
        · rw [List.mem_singleton.mp hx]
          refine ⟨fun nil => ?_,leafy⟩
          have len := below.length_eq
          simp only [nil,under,List.flatMap_nil,List.length_nil,span,List.length_take,List.length_drop] at len
          have := (List.getElem?_eq_some_iff.mp hk).1
          omega
      · rw [span_split (Nat.zero_le _) (by omega : i.val ≤ e.val),pushed push]
        unfold rows
        rw [List.flatMap_append]
        refine List.rel_append all ?_
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
        rw [List.forall₂_map_right_iff]
        refine forall_mem below fun x hx l is => ?_
        obtain ⟨z,g,l',hz⟩ := span_mem hx
        obtain ⟨is,q,hq,name_⟩ := is
        have := alike z x g l' hz
        rw [head_at hq] at this
        simp only [head,Bool.false_eq_true,ite_false,List.cons.injEq,and_true] at this
        exact ⟨is,q,hq,(rank_inj this).symm,name_⟩
      · rw [pushed push]
        refine ⟨List.pairwise_append.mpr ⟨sorted.types,by simp,fun x hx y hy => ?_⟩,fun x hx => ?_⟩
        · rw [List.mem_singleton.mp hy]; exact above x hx k p hk hp
        · rcases List.mem_append.mp hx with hx | hx
          · exact sorted.names x hx
          · rw [List.mem_singleton.mp hx]; exact rises
      · intro x hx l q hl hq
        have next : rank p.typ < rank q.typ := by
          refine lt_of_le_of_ne (typ_le (o.less lt hk hl hp hq)) fun eq => ends l hl ?_
          rw [head_at hq]
          simp only [head,Bool.false_eq_true,ite_false,eq]
        rw [pushed push] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact lt_trans (above x hx k p hk hp) next
        · rw [List.mem_singleton.mp hx]; exact next
    · rw [ite_eq_right (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)] at run
      simp only [ok.injEq] at run
      subst run
      simp only at h
      subst h
      exact ⟨by rwa [show i.val = kept.val.length by omega,whole] at all,sorted,full⟩

/-- **The tree has the kept resources**, in order and with sorted directories. -/
theorem types_run {ts : alloc.vec.Vec tree.Typed} (o : Ordered pieces.val kept.val) (h : merge.types pieces kept = ok ts) :
    List.Forall₂ (Row pieces.val) kept.val (rows ts.val) ∧ Sorted ts.val ∧ Filled ts.val :=
  types_loop o _ 0#usize (alloc.vec.Vec.new _) ts (Nat.le_refl _) (Nat.zero_le _) (by simp [span,rows]) ⟨by simp,by simp⟩ (fun x hx => by simp at hx) (fun x hx => by simp at hx) h

#print axioms types_run
end ResourceNested

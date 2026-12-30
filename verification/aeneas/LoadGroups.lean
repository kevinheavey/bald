import SectionLoads

/-! The LOADs of a default layout hold every allocated section once, in order, with the permissions they need. -/
open Aeneas Aeneas.Std Result
namespace LoadGroups
open bald_layout_segments SectionLoads
set_option linter.unusedSimpArgs false

theorem pick (c : Prop) [Decidable c] (a b : Bool) : (if c then ok a else ok b : Result Bool) = ok (if c then a else b) := by
  split <;> rfl

theorem shares_exact (r : Grouping) (flags last : Std.U32) (s : Section) (p g : Std.U32) :
    shares_load r flags last s (p,g) = ok (shares r flags last s p g) := by
  obtain ⟨_,_,_,t,_,w',x'⟩ := consts
  obtain ⟨lld,free,ro,xo,ins⟩ := r
  unfold shares_load shares zeroTail threadLocal
  simp only [t,w',x',bind_ok,lift,nobits_exact,pick]
  refine congrArg ok ?_
  by_cases a : flags = p
  · simp [a]
  by_cases b : last = g <;> by_cases c : (last ||| g) &&& 2#u32 = 0#u32 <;> cases ins <;> cases ro <;> cases lld <;>
    simp only [a,b,c,ite_true,ite_false,Bool.false_eq_true,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_and,
      Bool.false_and,Bool.or_false,Bool.false_or,Bool.true_or,Bool.or_true,Bool.and_true,Bool.and_false,ite_self] <;>
    cases xo <;> cases free <;> grind

/-- `PF_W` in program header flags. -/
def writes (p : Std.U32) : Prop := p.val.testBit 1

theorem writes_mask (p : Std.U32) : (p &&& 2#u32 = 0#u32) ↔ ¬ writes p := by
  have two : (2#u32 : Std.U32).val = 2 ^ 1 := rfl
  rw [UScalar.eq_equiv,UScalar.val_and,two,Nat.and_two_pow]
  unfold writes
  cases h : p.val.testBit 1 <;> simp

theorem writes_or (p q : Std.U32) : writes (p ||| q) ↔ writes p ∨ writes q := by
  simp [writes,UScalar.val_or,Nat.testBit_or]

theorem writes_perm (s : Section) : writes (perm s) ↔ writable s = true := by
  unfold perm writes
  cases writable s <;> by_cases h : s.flags &&& 4#u64 != 0#u64 <;> simp [h] <;> decide

theorem same_or (p : Std.U32) : p ||| p = p := by
  apply UScalar.eq_of_val_eq; simp

/-- Section `x` stands at position `j` and belongs to the mapping `s`. -/
def Holds (ss : List Section) (s : Segment) (j : Nat) (x : Section) : Prop :=
  s.first.val ≤ j ∧ j ≤ s.last.val ∧ ss[j]? = some x ∧ allocated x = true

/-- One LOAD. -/
structure Load (r : Grouping) (ss : List Section) (s : Segment) : Prop where
  starts : ∃ x, Holds ss s s.first.val x
  ends : ∃ x, Holds ss s s.last.val x
  /-- Its permissions are the union of what its sections need. -/
  flags : ∀ b, s.flags.val.testBit b = true ↔ ∃ j x, Holds ss s j x ∧ (perm x).val.testBit b = true
  /-- After zero-filled memory comes no section with file contents. -/
  filed : ∀ i j x y, Holds ss s i x → Holds ss s j y → i < j → (∀ k z, Holds ss s k z → ¬ (i < k ∧ k < j)) →
    zeroTail x = true → zeroFill y = true
  /-- Writable sections share a LOAD only with each other. -/
  apart : (∀ x ∈ ss, allocated x = true → zeroFill x = true → writable x = true) →
    ∀ j x, Holds ss s j x → (writes s.flags ↔ writable x = true)
  /-- With separate code, sections of a read-only LOAD all need the same permissions. -/
  separate : r.rosegment = true → ¬ writes s.flags → ∀ j x, Holds ss s j x → perm x = s.flags

/-- The LOADs of the first `n` sections. -/
structure Loads (r : Grouping) (ss : List Section) (n : Nat) (v : List Segment) : Prop where
  each : ∀ s ∈ v, Load r ss s ∧ s.last.val < n
  /-- LOADs keep the order of the sections and do not overlap. -/
  order : v.Pairwise (fun a b => a.last.val < b.first.val)
  /-- Every allocated section is in one. -/
  every : ∀ j x, j < n → ss[j]? = some x → allocated x = true → ∃ s ∈ v, s.first.val ≤ j ∧ j ≤ s.last.val
  /-- Neighbors that need the same permissions share a LOAD, unless zero-filled memory comes first and something else follows. -/
  together : ∀ j x y, j + 1 < n → ss[j]? = some x → ss[j+1]? = some y → allocated x = true → allocated y = true → perm x = perm y →
    (zeroTail x = true → zeroTail y = true) → ∀ s ∈ v, s.first.val ≤ j → j ≤ s.last.val → j + 1 ≤ s.last.val

theorem single (r : Grouping) {ss : List Section} {k : Std.Usize} {x : Section} (h : ss[k.val]? = some x) (a : allocated x = true)
    (s : Segment) (hf : s.first = k) (hl : s.last = k) (hp : s.flags = perm x) : Load r ss s := by
  have one : ∀ j y, Holds ss s j y → j = k.val ∧ y = x := by
    intro j y ⟨lo,hi,at_,_⟩
    have e : j = k.val := by rw [hf] at lo; rw [hl] at hi; omega
    subst e; rw [h] at at_; exact ⟨rfl,(Option.some.inj at_).symm⟩
  have here : Holds ss s k.val x := ⟨by rw [hf],by rw [hl],h,a⟩
  refine ⟨⟨x,by rw [hf]; exact here⟩,⟨x,by rw [hl]; exact here⟩,fun b => ⟨fun t => ⟨_,x,here,by rw [← hp]; exact t⟩,?_⟩,?_,?_,?_⟩
  · rintro ⟨j,y,m,t⟩; rw [hp,← (one j y m).2]; exact t
  · intro i j y z hi hj lt; have := (one _ _ hi).1; have := (one _ _ hj).1; omega
  · intro _ j y m; rw [(one j y m).2,hp]; exact writes_perm x
  · intro _ _ j y m; rw [(one j y m).2,hp]

/-- What it takes for a section to join. -/
theorem joined {r : Grouping} {flags last : Std.U32} {s : Section} (ins : r.inserted = false)
    (h : shares r flags last s (perm s) (perm s) = true) :
    flags = perm s ∨ (writes flags ∧ (writes (perm s) ∨ zeroTail s = true)) ∨
      (r.rosegment = false ∧ ¬ writes last ∧ ¬ writes (perm s)) := by
  have w := writes_mask flags
  have p := writes_mask (perm s)
  have b := writes_mask (last ||| perm s)
  rw [writes_or] at b
  simp only [shares,ins,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.false_and,Bool.false_eq_true,or_false,
    bne_iff_ne,ne_eq,Bool.not_eq_true'] at h
  tauto

theorem extend {r : Grouping} {ss : List Section} {s t : Segment} {k : Std.Usize} {x y : Section} (l : Load r ss s)
    (ins : r.inserted = false) (hx : ss[s.last.val]? = some x) (hy : ss[k.val]? = some y) (a : allocated y = true) (lt : s.last.val < k.val)
    (gap : ∀ j z, s.last.val < j → j < k.val → ss[j]? = some z → allocated z = false)
    (tail : zeroTail x = true → zeroFill y = true)
    (sh : shares r s.flags (perm x) y (perm y) (perm y) = true)
    (hf : t.first = s.first) (hl : t.last = k) (hp : t.flags = s.flags ||| perm y) : Load r ss t := by
  obtain ⟨x',hx'⟩ := l.ends
  obtain rfl : x' = x := by have := hx'.2.2.1; rw [hx] at this; exact (Option.some.inj this).symm
  have before := hx'.1
  have here : Holds ss t k.val y := ⟨by rw [hf]; omega,by rw [hl],hy,a⟩
  have old : ∀ j z, Holds ss s j z → Holds ss t j z := fun j z ⟨lo,hi,at_,al⟩ => ⟨by rw [hf]; exact lo,by rw [hl]; omega,at_,al⟩
  have cases_ : ∀ j z, Holds ss t j z → Holds ss s j z ∨ (j = k.val ∧ z = y) := by
    intro j z ⟨lo,hi,at_,al⟩
    rw [hf] at lo; rw [hl] at hi
    by_cases e : j = k.val
    · subst e; rw [hy] at at_; exact .inr ⟨rfl,(Option.some.inj at_).symm⟩
    · by_cases b : j ≤ s.last.val
      · exact .inl ⟨lo,b,at_,al⟩
      · have := gap j z (by omega) (by omega) at_; rw [al] at this; exact absurd this (by simp)
  have join := joined ins sh
  refine ⟨?_,⟨y,by rw [hl]; exact here⟩,?_,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := l.starts; exact ⟨z,by rw [hf]; exact old _ _ hz⟩
  · intro b
    rw [hp,UScalar.val_or,Nat.testBit_or,Bool.or_eq_true,l.flags]
    constructor
    · rintro (⟨j,z,m,t⟩ | t)
      · exact ⟨j,z,old _ _ m,t⟩
      · exact ⟨_,y,here,t⟩
    · rintro ⟨j,z,m,t⟩
      rcases cases_ j z m with m | ⟨_,rfl⟩
      · exact .inl ⟨j,z,m,t⟩
      · exact .inr t
  · intro i j u z hi hj lt' none zero
    rcases cases_ _ _ hj with hj | ⟨rfl,rfl⟩
    · rcases cases_ _ _ hi with hi | ⟨rfl,rfl⟩
      · exact l.filed i j u z hi hj lt' (fun k z m => none k z (old _ _ m)) zero
      · have := hj.2.1; omega
    · rcases cases_ _ _ hi with hi | ⟨rfl,rfl⟩
      · have e : i = s.last.val := by
          have := hi.2.1
          have := none _ _ (old _ _ hx')
          omega
        subst e
        have := hi.2.2.1; rw [hx] at this
        exact tail (by rw [Option.some.inj this]; exact zero)
      · omega
  · intro zeros j z m
    have member : y ∈ ss := List.mem_of_getElem? hy
    have wide : zeroTail y = true → writes (perm y) := fun h =>
      (writes_perm y).mpr (zeros y member a (by simp only [zeroTail,Bool.and_eq_true] at h; exact h.1))
    have last := (l.apart zeros _ _ hx').trans (writes_perm x').symm
    have same : writes s.flags ↔ writes (perm y) := by
      rcases join with e | ⟨w,e | e⟩ | ⟨_,n,m⟩
      · rw [e]
      · simp [w,e]
      · simp [w,wide e]
      · rw [last]; simp [n,m]
    have all : writes t.flags ↔ writes s.flags := by rw [hp,writes_or,same]; simp
    rcases cases_ _ _ m with m | ⟨_,rfl⟩
    · exact all.trans (l.apart zeros j z m)
    · exact all.trans (same.trans (writes_perm z))
  · intro ro none j z m
    rw [hp,writes_or,not_or] at none
    have e : s.flags = perm y := by
      rcases join with e | ⟨w,_⟩ | ⟨n,_⟩
      · exact e
      · exact absurd w none.1
      · rw [ro] at n; exact absurd n (by simp)
    have e' : t.flags = perm y := by rw [hp,e,same_or]
    rcases cases_ _ _ m with m | ⟨_,rfl⟩
    · rw [l.separate ro none.1 j z m,e,e']
    · exact e'.symm

/-! ## The loop -/

/-- What the loop knows after `n` sections. -/
structure Known (r : Grouping) (ss : List Section) (n : Nat) (v : List Segment) (last : Std.U32) (zero : Bool) : Prop where
  loads : Loads r ss n v
  few : v.length ≤ n
  tail : ∀ init s, v = init ++ [s] → ∃ x, ss[s.last.val]? = some x ∧ last = perm x ∧ zero = zeroTail x ∧
    (∀ y, (zeroTail x = true → zeroTail y = true) → perm y = perm x → shares r s.flags last y (perm y) (perm y) = true)

/-- A section that joined lets another one with its permissions join. -/
theorem again {r : Grouping} {flags last : Std.U32} {x y : Section} (h : shares r flags last x (perm x) (perm x) = true)
    (z : zeroTail x = true → zeroTail y = true) (e : perm y = perm x) : shares r (flags ||| perm x) (perm x) y (perm y) (perm y) = true := by
  rw [e]
  by_cases eq : flags = perm x
  · simp [shares,eq,same_or]
  have low : (last ||| perm x) &&& 2#u32 = 0#u32 → perm x &&& 2#u32 = 0#u32 := fun h => by
    rw [writes_mask,writes_or] at h; rw [writes_mask]; exact fun w => h (.inr w)
  have high : flags &&& 2#u32 ≠ 0#u32 → (flags ||| perm x) &&& 2#u32 ≠ 0#u32 := fun h => by
    rw [Ne,writes_mask,not_not] at h ⊢; rw [writes_or]; exact .inl h
  simp only [shares,same_or,eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true',decide_false,
    Bool.false_eq_true,false_or,or_false] at h ⊢
  rcases h with (⟨⟨a,b⟩,c⟩ | ⟨a,_⟩) | ⟨⟨a,b⟩,c⟩
  · exact .inl (.inl (.inr ⟨⟨a,high b⟩,c.imp id z⟩))
  · exact .inl (.inr ⟨a,trivial⟩)
  · exact .inr ⟨⟨a,b.imp id fun b => ⟨b.2,b.2⟩⟩,low c⟩

/-- The last LOAD ends at the section before `k`, if that section is loaded. -/
theorem Known.close {r ss k v last zero x} (h : Known r ss (k+1) v last zero) (at_ : ss[k]? = some x) (a : allocated x = true) :
    ∃ init s, v = init ++ [s] ∧ s.last.val = k := by
  obtain ⟨u,m,lo,hi⟩ := h.loads.every k x (by omega) at_ a
  rcases List.eq_nil_or_concat v with nil | ⟨init,s,e⟩
  · rw [nil] at m; cases m
  have e : v = init ++ [s] := by simpa using e
  refine ⟨init,s,e,?_⟩
  obtain ⟨load,lt⟩ := h.loads.each s (by simp [e])
  rw [e] at m
  rcases List.mem_append.mp m with m | m
  · have := (List.pairwise_append.mp (e ▸ h.loads.order)).2.2 u m s (by simp)
    obtain ⟨w,hw⟩ := load.starts
    have := hw.2.1
    omega
  · obtain rfl := List.mem_singleton.mp m
    omega

theorem Known.skip {r ss n v last zero x} (h : Known r ss n v last zero) (at_ : ss[n]? = some x) (no : allocated x = false) :
    Known r ss (n + 1) v last zero := by
  refine ⟨⟨fun s m => ⟨(h.loads.each s m).1,Nat.lt_succ_of_lt (h.loads.each s m).2⟩,h.loads.order,fun j y lt is a => ?_,
    fun j y z lt is js a b => ?_⟩,Nat.le_succ_of_le h.few,h.tail⟩
  · by_cases e : j = n
    · subst e; rw [at_] at is; rw [← Option.some.inj is,no] at a; exact absurd a (by simp)
    · exact h.loads.every j y (by omega) is a
  · by_cases e : j + 1 = n
    · subst e; rw [at_] at js; rw [← Option.some.inj js,no] at b; exact absurd b (by simp)
    · exact h.loads.together j y z (by omega) is js a b

theorem Known.push {r ss v last zero x} {k : Std.Usize} (h : Known r ss k.val v last zero) (at_ : ss[k.val]? = some x)
    (a : allocated x = true) (s : Segment) (hf : s.first = k) (hl : s.last = k) (hp : s.flags = perm x)
    (why : ∀ init s, v = init ++ [s] → ¬((zero = true → zeroFill x = true) ∧ shares r s.flags last x (perm x) (perm x) = true)) :
    Known r ss (k.val + 1) (v ++ [s]) (perm x) (zeroTail x) := by
  refine ⟨⟨?_,?_,?_,?_⟩,by simpa using h.few,?_⟩
  · intro t m
    rcases List.mem_append.mp m with m | m
    · exact ⟨(h.loads.each t m).1,Nat.lt_succ_of_lt (h.loads.each t m).2⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨single r at_ a t hf hl hp,by rw [hl]; omega⟩
  · refine List.pairwise_append.mpr ⟨h.loads.order,List.pairwise_singleton _ _,fun t m u n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    rw [hf]; exact (h.loads.each t m).2
  · intro j y lt is b
    by_cases e : j = k.val
    · exact ⟨s,by simp,by rw [hf]; omega,by rw [hl]; omega⟩
    · obtain ⟨t,m,p⟩ := h.loads.every j y (by omega) is b
      exact ⟨t,List.mem_append_left _ m,p⟩
  · intro j y z lt is js b c e f t m lo hi
    by_cases n : j + 1 = k.val
    · exfalso
      rw [← n] at h at_
      obtain ⟨init,u,e',l⟩ := h.close is b
      obtain ⟨y',ys,_,z',go⟩ := h.tail init u e'
      rw [l,is] at ys; obtain rfl := Option.some.inj ys
      rw [at_] at js; obtain rfl := Option.some.inj js
      exact why init u e' ⟨by rw [z']; exact fun h => ((Bool.and_eq_true _ _).mp (f h)).1,go _ f e.symm⟩
    · rcases List.mem_append.mp m with m | m
      · exact h.loads.together j y z (by omega) is js b c e f t m lo hi
      · obtain rfl := List.mem_singleton.mp m
        rw [hf] at lo; omega
  · intro init t e
    obtain ⟨_,e⟩ := List.append_inj' e rfl
    obtain rfl := List.cons.inj e |>.1
    exact ⟨x,by rw [hl]; exact at_,rfl,rfl,fun y _ e => by simp [shares,hp,e]⟩

theorem Known.join {r ss init last zero x} {s t : Segment} {k : Std.Usize} (ins : r.inserted = false)
    (h : Known r ss k.val (init ++ [s]) last zero) (at_ : ss[k.val]? = some x) (a : allocated x = true)
    (tail : zero = true → zeroFill x = true) (sh : shares r s.flags last x (perm x) (perm x) = true)
    (hf : t.first = s.first) (hl : t.last = k) (hp : t.flags = s.flags ||| perm x) :
    Known r ss (k.val + 1) (init ++ [t]) (perm x) (zeroTail x) := by
  obtain ⟨y,at',rfl,rfl,_⟩ := h.tail _ _ rfl
  obtain ⟨load,lt⟩ := h.loads.each s (by simp)
  obtain ⟨o,_,o'⟩ := List.pairwise_append.mp h.loads.order
  have gap : ∀ j z, s.last.val < j → j < k.val → ss[j]? = some z → allocated z = false := by
    intro j z lo hi is
    by_contra al
    obtain ⟨u,m,p,q⟩ := h.loads.every j z hi is (by simpa using al)
    rcases List.mem_append.mp m with m | m
    · have := o' u m s (by simp)
      obtain ⟨w,hw⟩ := load.starts
      have := hw.2.1
      omega
    · obtain rfl := List.mem_singleton.mp m; omega
  refine ⟨⟨?_,?_,?_,?_⟩,by have := h.few; simp at this ⊢; omega,?_⟩
  · intro u m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨l,b⟩ := h.loads.each u (List.mem_append_left _ m); exact ⟨l,by omega⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨extend load ins at' at_ a lt gap tail sh hf hl hp,by rw [hl]; omega⟩
  · refine List.pairwise_append.mpr ⟨o,List.pairwise_singleton _ _,fun u m w n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    rw [hf]; exact o' u m s (by simp)
  · intro j z b is al
    by_cases e : j = k.val
    · obtain ⟨w,hw⟩ := load.starts
      have := hw.2.1
      exact ⟨t,by simp,by rw [hf]; omega,by rw [hl]; omega⟩
    · obtain ⟨u,m,p,q⟩ := h.loads.every j z (by omega) is al
      rcases List.mem_append.mp m with m | m
      · exact ⟨u,List.mem_append_left _ m,p,q⟩
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨t,by simp,by rw [hf]; exact p,by rw [hl]; omega⟩
  · intro j y' z b is js c d e f u m lo hi
    rcases List.mem_append.mp m with m | m
    · by_cases n : j + 1 = k.val
      · have := o' u m s (by simp)
        obtain ⟨w,hw⟩ := load.starts
        have := hw.2.1
        omega
      · exact h.loads.together j y' z (by omega) is js c d e f u (List.mem_append_left _ m) lo hi
    · obtain rfl := List.mem_singleton.mp m
      rw [hl]; omega
  · intro init' u e
    obtain ⟨_,e⟩ := List.append_inj' e rfl
    obtain rfl := List.cons.inj e |>.1
    exact ⟨x,by rw [hl]; exact at_,rfl,rfl,fun y z e => by rw [hp]; exact again sh z e⟩

theorem empty (p : Std.U32) (k : Std.Usize) : ∃ s, empty_segment p k = ok s ∧ s.first = k ∧ s.last = k ∧ s.flags = p :=
  ⟨_,rfl,rfl,rfl,rfl⟩

/-- `default_segments` succeeds, and its LOADs are as `Loads` says. -/
theorem grouped (r : Grouping) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss)
    (ins : r.inserted = false) : ∃ v, default_segments outsecs order r = ok v ∧ Loads r ss ss.length v.val := by
  obtain ⟨al,_,_,tl,r',_,_⟩ := consts
  have fits := o.fits
  unfold default_segments default_segments_loop
  simp only [r',bind_ok]
  refine SectionLoads.run _ ss.length
    (fun n a => a.2.2.2.val = n ∧ n ≤ ss.length ∧ Known r ss n a.1.val a.2.1 a.2.2.1) _ ?_ 0 _ ⟨rfl,Nat.zero_le _,?_⟩
  swap
  · exact ⟨⟨by simp,by simp,fun j _ lt => absurd lt (by omega),fun j _ _ lt => absurd lt (by omega)⟩,by simp,by simp⟩
  rintro n ⟨v,last,zero,k⟩ ⟨rfl,le,known⟩
  have len : (Slice.len order).val = ss.length := by simpa using o.length
  replace le : k.val ≤ ss.length := le
  simp only at known ⊢
  unfold default_segments_loop.body
  by_cases lt : k.val < ss.length
  swap
  · refine .inr ⟨v,?_,?_⟩
    · have : ¬ k < Slice.len order := by rw [UScalar.lt_equiv,len]; exact lt
      simp only [this,ite_false]
    · have e : k.val = ss.length := by omega
      rw [← e]; exact known.loads
  left
  have more : k < Slice.len order := by rw [UScalar.lt_equiv,len]; exact lt
  obtain ⟨x,at_⟩ : ∃ x, ss[k.val]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨id,i,f1,f2,f3⟩ := o.fetch k at_
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  have room : v.val.length < Std.Usize.max := by have := known.few; omega
  simp only [more,ite_true,f1,f2,f3,al,bind_ok,lift]
  by_cases a : allocated x = true
  swap
  · have a : allocated x = false := by simpa using a
    have a' : (x.flags &&& 2#u64 != 0#u64) = false := a
    refine ⟨(v,last,zero,k'),?_,lt,u3,lt,known.skip at_ a⟩
    simp only [a',Bool.false_eq_true,ite_false,bind_ok,u1,u2]
    rfl
  have a' : (x.flags &&& 2#u64 != 0#u64) = true := a
  have zt : (if zeroFill x = true then ok (decide (x.flags &&& 1024#u64 = 0#u64)) else ok false : Result Bool) = ok (zeroTail x) := by
    unfold zeroTail threadLocal
    cases zeroFill x <;> by_cases h : x.flags &&& 1024#u64 = 0#u64 <;> simp [h]
  obtain ⟨s',mk,sf,sl,sp⟩ := empty (perm x) k
  obtain ⟨w,pushed,wv⟩ := Straight.result (alloc.vec.Vec.push_spec v s' room)
  have new := known.push at_ a s' sf sl sp
  rw [← wv] at new
  simp only [a',ite_true,perm_exact,nobits_exact,bind_ok,tl,zt,shares_exact,mk,pushed,u1,u2]
  rcases List.eq_nil_or_concat v.val with nil | ⟨init,s,v'⟩
  · have none_ : (alloc.vec.Vec.len v != 0#usize) = false := by
      have : (alloc.vec.Vec.len v) = 0#usize := by apply UScalar.eq_of_val_eq; simp [nil]
      simp [this]
    refine ⟨(w,perm x,zeroTail x,k'),?_,lt,u3,lt,new fun init s e => by simp [nil] at e⟩
    simp only [none_,Bool.false_eq_true,ite_false,bind_ok]
    rfl
  · have v' : v.val = init ++ [s] := by simpa using v'
    have vl : (alloc.vec.Vec.len v).val = init.length + 1 := by simp [v']
    have some_ : (alloc.vec.Vec.len v != 0#usize) = true := by
      have : (alloc.vec.Vec.len v) ≠ 0#usize := by intro e; rw [e] at vl; simp at vl
      simpa using this
    obtain ⟨m,m1,m2,m3⟩ := Straight.minusSize (alloc.vec.Vec.len v) 1#usize (by rw [vl]; simp)
    have at' : v.val[m.val]? = some s := by rw [m3,vl,v']; simp
    have none_ : ∀ t, (v.set m t).val = init ++ [t] := by
      intro t
      have : m.val = init.length := by rw [m3,vl]; simp
      simp [v',this]
    simp only [some_,ite_true,m1,m2,bind_ok,read at',edit at']
    by_cases c : (zero = true → zeroFill x = true) ∧ shares r s.flags last x (perm x) (perm x) = true
    · rw [v'] at known
      have grown := known.join (t := {s with flags := s.flags ||| perm x, last := k}) ins at_ a c.1 c.2 rfl rfl rfl
      rw [← none_] at grown
      refine ⟨(v.set m {s with flags := s.flags ||| perm x, last := k},perm x,zeroTail x,k'),?_,lt,u3,lt,grown⟩
      cases zero
      · simp only [Bool.false_eq_true,ite_false,ite_true,c.2,bind_ok]
        simp
      · simp only [ite_true,c.1 rfl,c.2,bind_ok]
        simp
    · refine ⟨(w,perm x,zeroTail x,k'),?_,lt,u3,lt,new fun init' t e => ?_⟩
      swap
      · rw [v'] at e
        obtain ⟨_,e⟩ := List.append_inj' e rfl
        obtain rfl := List.cons.inj e |>.1
        exact c
      cases zero
      · have : shares r s.flags last x (perm x) (perm x) = false := by simpa using c
        simp only [Bool.false_eq_true,ite_false,this,bind_ok]
        rfl
      · cases h : zeroFill x
        · simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok]
          rfl
        · have : shares r s.flags last x (perm x) (perm x) = false := by simpa [h] using c
          simp only [Bool.false_eq_true,ite_false,ite_true,this,bind_ok]
          rfl

/-- Loaded sections next to each other share a LOAD if they need the same permissions and zero-filled memory comes last. -/
theorem Loads.joined {r ss n v} (l : Loads r ss n v) {p : Std.U32} {a b : Nat} (le : a ≤ b) (lt : b < n)
    (each : ∀ j, a ≤ j → j ≤ b → ∃ x, ss[j]? = some x ∧ allocated x = true ∧ perm x = p)
    (tail : ∀ j x y, a ≤ j → j < b → ss[j]? = some x → ss[j+1]? = some y → zeroTail x = true → zeroTail y = true) :
    ∃ s ∈ v, s.first.val ≤ a ∧ b ≤ s.last.val := by
  obtain ⟨x,at_,al,-⟩ := each a (Nat.le_refl _) le
  obtain ⟨s,m,lo,hi⟩ := l.every a x (by omega) at_ al
  refine ⟨s,m,lo,?_⟩
  have go : ∀ d, a + d ≤ b → a + d ≤ s.last.val := by
    intro d
    induction d with
    | zero => exact fun _ => hi
    | succ d ih =>
      intro h
      obtain ⟨y,h1,h2,h3⟩ := each (a+d) (by omega) (by omega)
      obtain ⟨z,k1,k2,k3⟩ := each (a+d+1) (by omega) (by omega)
      exact l.together (a+d) y z (by omega) h1 k1 h2 k2 (h3.trans k3.symm) (tail (a+d) y z (by omega) (by omega) h1 k1) s m (by omega) (ih (by omega))
  have := go (b-a) (by omega)
  omega

/-- In particular if none is zero-filled memory. -/
theorem Loads.run {r ss n v} (l : Loads r ss n v) {p : Std.U32} {a b : Nat} (le : a ≤ b) (lt : b < n)
    (each : ∀ j, a ≤ j → j ≤ b → ∃ x, ss[j]? = some x ∧ allocated x = true ∧ perm x = p ∧ zeroTail x = false) :
    ∃ s ∈ v, s.first.val ≤ a ∧ b ≤ s.last.val :=
  l.joined (p := p) le lt (fun j lo hi => by obtain ⟨x,h1,h2,h3,-⟩ := each j lo hi; exact ⟨x,h1,h2,h3⟩) fun j x y lo hi f _ z => by
    obtain ⟨x',g,-,-,no⟩ := each j lo (by omega)
    obtain rfl := Option.some.inj (f.symm.trans g)
    rw [no] at z; cases z

/-- A bound on the number of LOADs. `phase` numbers the positions, and grows wherever a LOAD ends. -/
theorem Loads.few {r ss n v} (l : Loads r ss n v) (phase : Nat → Nat) (m : Nat)
    (front : ∀ (i j : Nat) x y, i < j → ss[i]? = some x → ss[j]? = some y → allocated y = true → allocated x = true)
    (small : ∀ (i : Nat) x, ss[i]? = some x → allocated x = true → phase i < m)
    (grows : ∀ (i j : Nat) x y, i < j → ss[i]? = some x → ss[j]? = some y → allocated x = true → allocated y = true → phase i ≤ phase j)
    (same : ∀ (i j : Nat) x y, i < j → ss[i]? = some x → ss[j]? = some y → allocated x = true → allocated y = true → phase i = phase j →
      perm x = perm y ∧ (zeroTail x = true → zeroTail y = true)) : v.length ≤ m := by
  have up_ : (v.map fun s => phase s.first.val).Pairwise (· < ·) := by
    refine List.pairwise_map.mpr (l.order.imp_of_mem fun {s t} hs ht lt => ?_)
    obtain ⟨x,hx⟩ := (l.each s hs).1.starts
    obtain ⟨y,hy⟩ := (l.each t ht).1.starts
    obtain ⟨z,hz⟩ := (l.each s hs).1.ends
    obtain ⟨w,fw⟩ : ∃ w, ss[s.last.val + 1]? = some w :=
      ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hy.2.2.1).1; omega)⟩
    have aw : allocated w = true := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with e|h
      · have fy := hy.2.2.1
        rw [← e] at fy
        rw [Option.some.inj (fw.symm.trans fy)]; exact hy.2.2.2
      · exact front _ _ w y h fw hy.2.2.1 hy.2.2.2
    have a : phase s.first.val ≤ phase s.last.val := by
      rcases Nat.eq_or_lt_of_le hz.1 with e|h
      · rw [e]
      · exact grows _ _ x z h hx.2.2.1 hz.2.2.1 hx.2.2.2 hz.2.2.2
    have b : phase (s.last.val + 1) ≤ phase t.first.val := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with e|h
      · exact Nat.le_of_eq (congrArg phase e)
      · exact grows _ _ w y h fw hy.2.2.1 aw hy.2.2.2
    have c : phase s.last.val ≤ phase (s.last.val + 1) := grows _ _ z w (Nat.lt_succ_self _) hz.2.2.1 fw hz.2.2.2 aw
    have d : phase s.last.val ≠ phase (s.last.val + 1) := fun e => by
      obtain ⟨p,q⟩ := same _ _ z w (Nat.lt_succ_self _) hz.2.2.1 fw hz.2.2.2 aw e
      have := l.together s.last.val z w (by have := (l.each t ht).2; have := hy.2.1; omega) hz.2.2.1 fw hz.2.2.2 aw p q s hs hz.1 (Nat.le_refl _)
      omega
    omega
  have once : (v.map fun s => phase s.first.val).Nodup := up_.imp fun h => Nat.ne_of_lt h
  simpa using (List.Nodup.subperm once (l₂ := List.range m) (fun k h => by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx⟩ := (l.each s hs).1.starts
    exact List.mem_range.mpr (small _ x hx.2.2.1 hx.2.2.2))).length_le

#print axioms grouped
#print axioms Loads.few
#print axioms Loads.run

end LoadGroups

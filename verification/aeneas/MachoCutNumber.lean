import MachoCutFind

/-! The pieces of every section, and their numbers. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoLink.Bald (Follow)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Cuts in order, once each, with one at the start. -/
structure Ordered (before after : List Std.U64) : Prop where
  up : after.Pairwise fun a b => a.val < b.val
  first : after.head? = some 0#u64
  from_ : ∀ c ∈ after, c = 0#u64 ∨ c ∈ before

theorem order_ok {v w : alloc.vec.Vec Std.U64} (h : order v = ok w) : Ordered v.val w.val := by
  unfold order at h
  peel h with v1 put_
  have v1_ : v1.val = 0#u64 :: v.val := by
    unfold alloc.vec.Vec.insert at put_
    split at put_
    · split at put_
      · cases same put_; simp
      · exact (failed put_).elim
    · exact (failed put_).elim
  two h with s back open_
  cases same open_
  peel h with s2 sort
  have sorted := core.slice.Slice.sort_unstable_u64.spec v1.slice
  rw [show core.slice.Slice.sort_unstable_u64 core.cmp.OrdU64 v1.slice = ok s2 from sort] at sorted
  simp only [WP.spec_ok] at sorted
  obtain ⟨perm,up⟩ := sorted
  have : Std.Antisymm (fun a b : Std.U64 => a.val ≤ b.val) := ⟨fun _ _ h1 h2 => UScalar.eq_of_val_eq (Nat.le_antisymm h1 h2)⟩
  have once := alloc.vec.Vec.dedup_sorted core.cmp.PartialEqU64 (fun a b => by simp) (fun a b : Std.U64 => a.val ≤ b.val) (v := ⟨s2⟩) up
  rw [show alloc.vec.Vec.dedup core.cmp.PartialEqU64 (⟨s2⟩ : alloc.vec.Vec Std.U64) = ok w from h] at once
  simp only [WP.spec_ok] at once
  have once : w.val = s2.val.dedup := once
  have members : ∀ c, c ∈ w.val ↔ c = 0#u64 ∨ c ∈ v.val := fun c => by
    rw [once,List.mem_dedup,perm.mem_iff,show v1.slice.val = 0#u64 :: v.val from v1_,List.mem_cons]
  have strict : w.val.Pairwise fun a b => a.val < b.val := by
    have low : w.val.Pairwise fun a b => a.val ≤ b.val := by rw [once]; exact up.sublist (List.dedup_sublist _)
    have apart : w.val.Pairwise fun a b => a ≠ b := by rw [once]; exact List.nodup_dedup _
    refine (low.and apart).imp fun {a b} both => ?_
    have : a.val ≠ b.val := fun e => both.2 (UScalar.eq_of_val_eq e)
    have := both.1
    omega
  refine ⟨strict,?_,fun c m => (members c).mp m⟩
  have zero := (members 0#u64).mpr (.inl rfl)
  cases e : w.val with
  | nil => rw [e] at zero; cases zero
  | cons a l =>
    rw [e] at zero strict
    rcases List.mem_cons.mp zero with rfl | m
    · rfl
    · have := (List.pairwise_cons.mp strict).1 _ m
      simp at this

/-- The pieces of section `s`, cut at `cs`, with numbers from `next`. -/
structure Pieced (s : MachoSection) (cs : List Std.U64) (next : Nat) (ps : List Cell) : Prop where
  some_ : ps ≠ []
  follow : Follow s.size.val 0 (ps.map cell)
  numbers : ps.map (·.2.2.val) = List.range' next ps.length
  cuts : ∀ q ∈ ps, q.1 = 0#u64 ∨ q.1 ∈ cs
  several : ps.length ≠ 1 → 2 ≤ cs.length ∧ s.addr.val + s.size.val < 2^64

theorem follow_more {b n c : Nat} : ∀ {ps : List MachoLink.Bald.Piece} {p : Nat}, Follow b p ps → b ≤ c → Follow c p (ps ++ [(b,c,n)])
  | [], _, h, le => ⟨h.symm,le,rfl⟩
  | (_,_,_) :: _, _, ⟨a,h,more⟩, le => ⟨a,h,follow_more more le⟩

/-- Before cut `j` of section `si`. -/
structure Within (cs : List Std.U64) (size next0 si : Nat) (before : List (alloc.vec.Vec Cell)) (j : Nat) (pieces : List (alloc.vec.Vec Cell)) (next : Nat) : Prop where
  others : ∃ v, pieces = before.set si v ∧ v.val.length = j ∧ Follow ((cs[j]?.map (·.val)).getD size) 0 (v.val.map cell) ∧
    v.val.map (·.2.2.val) = List.range' next0 j ∧ ∀ q ∈ v.val, q.1 ∈ cs
  next : next = next0 + j
  within : j ≤ cs.length

theorem inner_ok {cuts : Slice (alloc.vec.Vec Std.U64)} {size : Std.U64} {si next next' : Std.Usize} {cs : alloc.vec.Vec Std.U64} {pieces pieces' : alloc.vec.Vec (alloc.vec.Vec Cell)}
    (cut : cuts.val[si.val]? = some cs) (up : cs.val.Pairwise fun a b => a.val < b.val) (first : cs.val.head? = some 0#u64) (fits : ∀ c ∈ cs.val, c.val ≤ size.val)
    (_low : next.val + cs.val.length < 2^24) {v0 : alloc.vec.Vec Cell} (empty : pieces.val[si.val]? = some v0) (none_ : v0.val = [])
    (h : number_loop0_loop0 ⟨⟨cs.slice,0⟩,0#usize⟩ cuts pieces next size si = ok (pieces',next')) :
    ∃ v : alloc.vec.Vec Cell, pieces'.val = pieces.val.set si.val v ∧ v.val.length = cs.val.length ∧ Follow size.val 0 (v.val.map cell) ∧
      v.val.map (·.2.2.val) = List.range' next.val v.val.length ∧ (∀ q ∈ v.val, q.1 ∈ cs.val) ∧ next'.val = next.val + v.val.length := by
  unfold number_loop0_loop0 at h
  have last := loop_ok (Inv := fun x => ∃ j, Before cs.slice j x.1 ∧ Within cs.val size.val next.val si.val pieces.val j x.2.1.val x.2.2.val) (left := fun x => cs.val.length - x.1.iter.i)
    (Post := fun x => Within cs.val size.val next.val si.val pieces.val cs.val.length x.1.val x.2.val) ?goes ?stops _ _ ⟨0,⟨rfl,rfl⟩,?start⟩ h
  · obtain ⟨⟨v,e,long,follow,numbers,from_⟩,sum_,_⟩ := last
    exact ⟨v,e,long,by simpa using follow,by rw [numbers,long],from_,by rw [sum_,long]⟩
  case start =>
    refine ⟨⟨v0,?_,by simp [none_],?_,by simp [none_],by simp [none_]⟩,by simp,by simp⟩
    · obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp empty
      rw [List.set_getElem_self]
    · rw [none_]
      cases e : cs.val with
      | nil => rw [e] at first; cases first
      | cons a l => rw [e] at first; cases first; simp [Follow]
  case goes =>
    rintro ⟨it,ps,n⟩ ⟨it',ps',n'⟩ ⟨j,at_,inv⟩ run
    try dsimp only at at_ inv run ⊢
    unfold number_loop0_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,x,rfl,hi,hx,at1⟩
    · cases same run
    try dsimp only at run
    obtain ⟨⟨v,e,long,follow,numbers,from_⟩,sum_,le⟩ := inv
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    have lt : j < cs.val.length := lt
    have hx : cs.val[j]? = some x := hx
    peel run with c get
    have get := entry get
    rw [cut] at get
    cases get
    peel run with k plus1
    have k_ : k.val = j+1 := by rw [← hi]; sum plus1 under (alloc.vec.Vec.len cs)
    peel run with o1 get1
    have get1 := got get1
    peel run with o2 copy
    cases same copy
    peel run with stop is
    have stop_ : stop.val = (cs.val[j+1]?.map (·.val)).getD size.val := by
      have get1 : cs.val[k.val]? = o1 := by rw [deref_is] at get1; exact get1
      rw [← same is,← k_,get1]
      cases o1 <;> rfl
    have above : x.val ≤ stop.val := by
      rw [stop_]
      by_cases more : j+1 < cs.val.length
      · rw [List.getElem?_eq_getElem more]
        obtain ⟨h1,rfl⟩ := List.getElem?_eq_some_iff.mp hx
        exact Nat.le_of_lt (List.pairwise_iff_getElem.mp up j (j+1) _ _ (by omega))
      · rw [List.getElem?_eq_none (by omega)]
        exact fits x (List.mem_of_getElem? hx)
    rcases tested run with ⟨_,run⟩ | ⟨no,_⟩
    · two run with w back open_
      obtain ⟨here,there⟩ := opened_vec open_
      have si_ : si.val < pieces.val.length := (List.getElem?_eq_some_iff.mp empty).1
      rw [e,List.getElem?_set_self si_] at here
      cases here
      peel run with w1 push
      have push := MachoInput.pushed push
      peel run with n1 plus2
      cases same run
      have n1_ : n'.val = n.val+1 := by sum plus2 under 16777216#usize
      refine ⟨⟨j+1,at1,⟨w1,?_,?_,?_,?_,?_⟩,by omega,by omega⟩,?_⟩
      · rw [there,e,List.set_set]
      · rw [push]; simp [long]
      · rw [push,List.map_append,← stop_]
        rw [hx] at follow
        exact follow_more follow above
      · rw [push,List.map_append,numbers,List.range'_concat]
        simp [sum_]
      · intro q m
        rw [push] at m
        rcases List.mem_append.mp m with m | m
        · exact from_ q m
        · rw [List.mem_singleton.mp m]; exact List.mem_of_getElem? hx
      · rw [at_.1,at1.1]; simp only; omega
    · exact absurd above no
  case stops =>
    rintro ⟨it,ps,n⟩ ⟨ps',n'⟩ ⟨j,at_,inv⟩ run
    try dsimp only at at_ inv run ⊢
    unfold number_loop0_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,past⟩ | ⟨i,x,rfl,hi,hx,at1⟩
    · cases same run
      have past : cs.val.length ≤ j := past
      obtain rfl : j = cs.val.length := by have := inv.within; omega
      exact inv
    · exfalso
      try dsimp only at run
      peel run with c get
      peel run with k plus1
      peel run with o1 get1
      peel run with o2 copy
      peel run with stop is
      rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
      · two run with w back open_
        peel run with w1 push
        peel run with n1 plus2
        cases same run
      · cases same run

/-- What `number` has for the sections before `k`. -/
structure Numbered (old : List MachoSection) (cuts : List (alloc.vec.Vec Std.U64)) (k : Nat) (pieces : List (alloc.vec.Vec Cell)) (next : Nat) : Prop where
  long : pieces.length = old.length
  rest : ∀ i v, k ≤ i → pieces[i]? = some v → v.val = []
  each : ∀ i s v, i < k → old[i]? = some s → pieces[i]? = some v → ∃ cs n, cuts[i]? = some cs ∧ Pieced s cs.val n v.val
  numbers : (pieces.flatMap (·.val)).map (·.2.2.val) = List.range next
  small : next ≤ 0xffffff

theorem flat_set {w : alloc.vec.Vec Cell} : ∀ {l : List (alloc.vec.Vec Cell)} {k : Nat}, (∀ i v, k ≤ i → l[i]? = some v → v.val = []) → k < l.length →
    (l.set k w).flatMap (·.val) = l.flatMap (·.val) ++ w.val
  | [], _, _, lt => by simp at lt
  | a :: l, 0, empty, _ => by
    have rest : l.flatMap (·.val) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro v m
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
      exact empty (i+1) _ (by omega) (by simp [lt])
    have := empty 0 a (Nat.le_refl _) rfl
    simp [rest,this]
  | a :: l, k+1, empty, lt => by
    have := flat_set (w := w) (l := l) (k := k) (fun i v le e => empty (i+1) v (by omega) (by simpa using e)) (by simpa using lt)
    simp [this]

theorem Numbered.more {old cuts k pieces next} (at_ : Numbered old cuts k pieces next) {s cs w} (hs : old[k]? = some s) (hc : cuts[k]? = some cs)
    (new : Pieced s cs.val next w.val) (small : next + w.val.length ≤ 0xffffff) : Numbered old cuts (k+1) (pieces.set k w) (next + w.val.length) := by
  have lt : k < pieces.length := by rw [at_.long]; exact (List.getElem?_eq_some_iff.mp hs).1
  refine ⟨by simp [at_.long],fun i v le e => ?_,fun i t v less ht e => ?_,?_,small⟩
  · rw [List.getElem?_set_ne (by omega)] at e
    exact at_.rest i v (by omega) e
  · by_cases old_ : i < k
    · rw [List.getElem?_set_ne (by omega)] at e
      exact at_.each i t v old_ ht e
    · obtain rfl : i = k := by omega
      rw [List.getElem?_set_self lt] at e
      rw [hs] at ht
      cases e; cases ht
      exact ⟨cs,next,hc,new⟩
  · rw [flat_set at_.rest lt,List.map_append,at_.numbers,new.numbers,List.range_eq_range',List.range_eq_range']
    simpa using List.range'_append_1 (s := 0) (m := next) (n := w.val.length)

theorem whole_piece (s : MachoSection) (cs : List Std.U64) (next : Std.Usize) : Pieced s cs next.val [(0#u64,s.size,next)] :=
  ⟨by simp,by simp [Follow,cell],by simp,by simp,by simp⟩

/-- **The numbers are those of all pieces in order, and the pieces of a section follow each other.** -/
theorem number_ok {old : Slice MachoSection} {keep : Slice Bool} {cuts : Slice (alloc.vec.Vec Std.U64)} {pieces : alloc.vec.Vec (alloc.vec.Vec Cell)} {count : Std.Usize}
    (ready : ∀ (i : Nat) (s : MachoSection) (cs : alloc.vec.Vec Std.U64), old.val[i]? = some s → cuts.val[i]? = some cs → cs.val.Pairwise (fun a b => a.val < b.val) ∧ cs.val.head? = some 0#u64 ∧ ∀ c ∈ cs.val, c.val ≤ s.size.val)
    (h : number old keep cuts = ok (some (pieces,count))) : Numbered old.val cuts.val old.val.length pieces.val count.val := by
  unfold number at h
  dsimp only at h
  peel h with p0 fill
  have p0_ := filled (fresh_copy _) fill
  peel h with it0 start
  cases same start
  peel h with it1 start
  cases same start
  unfold number_loop0 at h
  refine loop_ok (Inv := fun x => ∃ k, Before old k x.1 ∧ Numbered old.val cuts.val k x.2.1.val x.2.2.val) (left := fun x => old.val.length - x.1.iter.i)
    (Post := fun x => ∀ p c, x = some (p,c) → Numbered old.val cuts.val old.val.length p.val c.val) ?goes ?stops _ _ ⟨0,⟨rfl,rfl⟩,?start⟩ h _ _ rfl
  case start =>
    refine ⟨by simp [p0_],fun i v _ e => ?_,fun _ _ _ lt => by omega,?_,by simp⟩
    · rw [p0_] at e
      rw [(List.mem_replicate.mp (List.mem_of_getElem? e)).2]; rfl
    · rw [p0_,show List.flatMap _ _ = [] from ?_]
      · simp
      · rw [List.flatMap_eq_nil_iff]
        intro v m
        rw [(List.mem_replicate.mp m).2]; rfl
  case goes =>
    rintro ⟨it,ps,n⟩ ⟨it',ps',n'⟩ ⟨k,at_,inv⟩ run
    try dsimp only at at_ inv run ⊢
    unfold number_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,s,rfl,hi,hs,at1⟩
    · cases same run
    try dsimp only at run
    peel run with cs get
    have hc := entry get
    rw [hi] at hc
    peel run with room less
    have small := inv.small
    have room_ : room.val = 0xffffff - n.val := by
      have : MOST_PIECES.val = 0xffffff := by simp [MOST_PIECES]
      rw [← this]
      diff less using (by omega)
    rcases tested run with ⟨_,run⟩ | ⟨fits,run⟩
    · cases same run
    have fits : cs.val.length < room.val := Nat.lt_of_not_le fits
    have lt : k < ps.val.length := by rw [inv.long]; exact (List.getElem?_eq_some_iff.mp hs).1
    have left_ : old.val.length - it1.iter.i < old.val.length - it.iter.i := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      rw [at_.1,at1.1]; simp only; omega
    have old_ : ∀ {v : alloc.vec.Vec Cell}, ps.val[k]? = some v → v.val = [] := fun e => inv.rest k _ (Nat.le_refl _) e
    have whole {v1 v2 : alloc.vec.Vec Cell} {back} {n1 : Std.Usize} (open_ : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Cell)) ps i = ok (v1,back))
        (push : alloc.vec.Vec.push v1 (0#u64,s.size,n) = ok v2) (n1_ : n1.val = n.val+1) : Numbered old.val cuts.val (k+1) (back v2).val n1.val := by
      obtain ⟨here,there⟩ := opened_vec open_
      rw [hi] at here there
      have push := MachoInput.pushed push
      rw [old_ here,List.nil_append] at push
      rw [there,n1_]
      have := inv.more (w := v2) hs hc (by rw [push]; exact whole_piece s cs.val n) (by rw [push]; simp; omega)
      rw [push] at this
      exact this
    peel run with b kept
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · two run with v1 back open_
      peel run with v2 push
      peel run with n1 plus1
      cases same run
      exact ⟨⟨k+1,at1,whole open_ push (by sum plus1 under 16777216#usize)⟩,left_⟩
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨many,run⟩
    · two run with v1 back open_
      peel run with v2 push
      peel run with n1 plus1
      cases same run
      exact ⟨⟨k+1,at1,whole open_ push (by sum plus1 under 16777216#usize)⟩,left_⟩
    peel run with o1 total
    rcases tested run with ⟨_,run⟩ | ⟨some_,run⟩
    · two run with v1 back open_
      peel run with v2 push
      peel run with n1 plus1
      cases same run
      exact ⟨⟨k+1,at1,whole open_ push (by sum plus1 under 16777216#usize)⟩,left_⟩
    peel run with i3 start
    cases same start
    peel run with i4 start
    cases same start
    rw [deref_is] at run
    two run with p1 n1 inner
    cases same run
    have many : 2 ≤ cs.val.length := by
      have : ¬cs.val.length ≤ 1 := many
      omega
    have hs' : old.val[k]? = some s := hs
    obtain ⟨up,first,inside⟩ := ready k s cs hs' hc
    obtain ⟨v,ps_,long,follow,numbers,from_,n1_⟩ := inner_ok (cs := cs) (by rw [hi]; exact hc) up first inside (by omega) (by rw [hi]; exact List.getElem?_eq_getElem lt) (old_ (List.getElem?_eq_getElem lt)) inner
    refine ⟨⟨k+1,at1,?_⟩,left_⟩
    rw [ps_,n1_,hi]
    refine inv.more hs hc ⟨fun e => by rw [e] at long; rw [← long] at many; simp at many,follow,numbers,fun q m => .inr (from_ q m),fun _ => ⟨many,?_⟩⟩ (by omega)
    have spec := U64.checked_add_bv_spec s.addr s.size
    rw [same total] at spec
    cases o1 with
    | none => simp at some_
    | some z =>
      have := z.hBounds
      simp only at spec
      scalar_tac
  case stops =>
    rintro ⟨it,ps,n⟩ r ⟨k,at_,inv⟩ run p c rfl
    try dsimp only at at_ inv run ⊢
    unfold number_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,past⟩ | ⟨i,s,rfl,hi,hs,at1⟩
    · cases same run
      refine ⟨inv.long,fun i v le e => by have := (List.getElem?_eq_some_iff.mp e).1; rw [inv.long] at this; omega,fun i s v lt hs e => inv.each i s v (by omega) hs e,inv.numbers,inv.small⟩
    · exfalso
      try dsimp only at run
      peel run with cs get
      peel run with room less
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · cases same run
      peel run with b kept
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · two run with v1 back open_
        peel run with v2 push
        peel run with n1 plus1
        cases same run
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · two run with v1 back open_
        peel run with v2 push
        peel run with n1 plus1
        cases same run
      peel run with o1 total
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · two run with v1 back open_
        peel run with v2 push
        peel run with n1 plus1
        cases same run
      peel run with i3 start
      peel run with i4 start
      two run with p1 n1 inner
      cases same run

#print axioms order_ok
#print axioms number_ok

end MachoCut

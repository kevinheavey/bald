import PeLinkLined

/-! How Bald's layout of a PE file comes about. See clanker-docs/pe-link-claim.md.

Before the output sections have addresses, each only has a size, and everything in it an offset. `Packed.Sound` says that nothing overlaps
there. Bald then only does a few things to sections: it gives something room at the end of one (`give`) or in a gap (`put`), puts one behind another (`merge`), and
moves the end of one up to make room before it (`shift`). Each keeps this. `Sound.laid` adds the addresses. -/
namespace PeLink.Meaning

structure Packed where
  /-- Size and alignment of the output sections. -/
  outs : List (Nat × Nat)
  /-- The number of the output section and the offset there. -/
  spot : Key → Option (Nat × Nat)

namespace Packed

structure Sound (y : Packed) (need : Key → Need) : Prop where
  room : ∀ k i p, y.spot k = some (i,p) → ∃ n g, y.outs[i]? = some (n,g) ∧ p+(need k).size ≤ n ∧ (need k).align ∣ p ∧ (need k).align ∣ g
  apart : ∀ k k' i p p', k ≠ k' → y.spot k = some (i,p) → y.spot k' = some (i,p') → (need k).size ≠ 0 → (need k').size ≠ 0 →
    p+(need k).size ≤ p' ∨ p'+(need k').size ≤ p ∨ ((need k).shared = true ∧ (need k').shared = true)

variable {y : Packed} {need : Key → Need}

/-- **Room at the end.** `k` gets the offset `p` in section `i`, behind all that is there. -/
theorem Sound.give (h : y.Sound need) {k : Key} {i n g p n' g' : Nat} (at_ : y.outs[i]? = some (n,g)) (after : n ≤ p)
    (fits : p+(need k).size ≤ n') (offset : (need k).align ∣ p) (align : (need k).align ∣ g') (keeps : g ∣ g') :
    ({outs := y.outs.set i (n',g'), spot := fun j => if j = k then some (i,p) else y.spot j} : Packed).Sound need := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  constructor
  · intro j o q hj
    dsimp only at hj ⊢
    split at hj
    · rename_i e
      cases hj
      exact ⟨n',g',by simp [lt],e ▸ fits,e ▸ offset,e ▸ align⟩
    · obtain ⟨m,f,ho,hm,hq,hf⟩ := h.room j o q hj
      by_cases same : i = o
      · subst same
        cases at_.symm.trans ho
        exact ⟨n',g',by simp [lt],by omega,hq,Nat.dvd_trans hf keeps⟩
      · exact ⟨m,f,by simp [same,ho],hm,hq,hf⟩
  · intro j j' o q q' ne hj hj' full full'
    dsimp only at hj hj'
    split at hj <;> split at hj'
    · rename_i e e'; exact (ne (e.trans e'.symm)).elim
    · cases hj
      obtain ⟨m,f,ho,hm,_⟩ := h.room j' _ _ hj'
      cases at_.symm.trans ho
      exact .inr (.inl (by omega))
    · cases hj'
      obtain ⟨m,f,ho,hm,_⟩ := h.room j _ _ hj
      cases at_.symm.trans ho
      exact .inl (by omega)
    · exact h.apart j j' o q q' ne hj hj' full full'

/-- **Room in a gap.** `k` gets the offset `p` in section `i`, where nothing else is. -/
theorem Sound.put (h : y.Sound need) {k : Key} {i n g p : Nat} (at_ : y.outs[i]? = some (n,g)) (fits : p+(need k).size ≤ n) (offset : (need k).align ∣ p) (align : (need k).align ∣ g)
    (free : ∀ j q, j ≠ k → y.spot j = some (i,q) → (need j).size ≠ 0 → q+(need j).size ≤ p ∨ p+(need k).size ≤ q) :
    ({y with spot := fun j => if j = k then some (i,p) else y.spot j} : Packed).Sound need := by
  constructor
  · intro j o q hj
    dsimp only at hj ⊢
    split at hj
    · rename_i e
      cases hj
      exact ⟨n,g,at_,e ▸ fits,e ▸ offset,e ▸ align⟩
    · exact h.room j o q hj
  · intro j j' o q q' ne hj hj' full full'
    dsimp only at hj hj'
    split at hj <;> split at hj'
    · rename_i e e'; exact (ne (e.trans e'.symm)).elim
    · rename_i e e'
      cases hj
      subst e
      exact (free j' q' e' hj' full').elim (fun h => .inr (.inl h)) .inl
    · rename_i e e'
      cases hj'
      subst e'
      exact (free j q e hj full).elim .inl fun h => .inr (.inl h)
    · exact h.apart j j' o q q' ne hj hj' full full'

/-- **More room, for nothing in particular.** -/
theorem Sound.grow (h : y.Sound need) {i n g n' g' : Nat} (at_ : y.outs[i]? = some (n,g)) (more : n ≤ n') (keeps : g ∣ g') :
    ({y with outs := y.outs.set i (n',g')} : Packed).Sound need := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨fun j o q hj => ?_,h.apart⟩
  obtain ⟨m,f,ho,hm,hq,hf⟩ := h.room j o q hj
  by_cases same : i = o
  · subst same
    cases at_.symm.trans ho
    exact ⟨n',g',by simp [lt],by omega,hq,Nat.dvd_trans hf keeps⟩
  · exact ⟨m,f,by simp [same,ho],hm,hq,hf⟩

/-- **A new section.** -/
theorem Sound.open_ (h : y.Sound need) (o : Nat × Nat) : ({y with outs := y.outs ++ [o]} : Packed).Sound need :=
  ⟨fun j i q hj => let ⟨m,f,ho,rest⟩ := h.room j i q hj; ⟨m,f,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1,ho],rest⟩,h.apart⟩

/-- **One section behind another.** All of `s` goes to `d`, at `by_` there. -/
theorem Sound.merge (h : y.Sound need) {s d n g m f by_ n' g' : Nat} {o : Nat × Nat} (ne : s ≠ d) (hs : y.outs[s]? = some (n,g)) (hd : y.outs[d]? = some (m,f))
    (after : m ≤ by_) (offset : g ∣ by_) (fits : by_+n ≤ n') (aligned : g ∣ g') (keeps : f ∣ g') :
    ({outs := (y.outs.set d (n',g')).set s o, spot := fun j => (y.spot j).map fun (i,p) => if i = s then (d,by_+p) else (i,p)} : Packed).Sound need := by
  have ls := (List.getElem?_eq_some_iff.mp hs).1
  have ld := (List.getElem?_eq_some_iff.mp hd).1
  constructor
  · intro j i q hj
    obtain ⟨⟨i',p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨m',f',ho,hm,hq,hf⟩ := h.room j i' p hp
    dsimp only at e ⊢
    split at e
    · rename_i same
      subst same
      cases e
      cases hs.symm.trans ho
      exact ⟨n',g',by simp [ne,ld],by omega,Nat.dvd_add (Nat.dvd_trans hf offset) hq,Nat.dvd_trans hf aligned⟩
    · rename_i other
      cases e
      by_cases same : d = i
      · subst same
        cases hd.symm.trans ho
        exact ⟨n',g',by simp [ne,ld],by omega,hq,Nat.dvd_trans hf keeps⟩
      · exact ⟨m',f',by simp [same,Ne.symm other,ho],hm,hq,hf⟩
  · intro j j' i q q' neq hj hj' full full'
    obtain ⟨⟨a,p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨⟨a',p'⟩,hp',e'⟩ := Option.map_eq_some_iff.mp hj'
    obtain ⟨_,_,ho,hm,_⟩ := h.room j a p hp
    obtain ⟨_,_,ho',hm',_⟩ := h.room j' a' p' hp'
    dsimp only at e e'
    split at e <;> split at e' <;> cases e <;> cases e'
    · rename_i sa sa'
      subst sa; subst sa'
      rcases h.apart j j' _ p p' neq hp hp' full full' with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr h)
    · cases hd.symm.trans ho'
      exact .inr (.inl (by omega))
    · cases hd.symm.trans ho
      exact .inl (by omega)
    · exact h.apart j j' _ _ _ neq hp hp' full full'

/-- **One section behind another, each thing with a new offset.** Bald packs a section again if `d` ends at a worse aligned place. -/
theorem Sound.repack (h : y.Sound need) {s d n g m f n' g' : Nat} {o : Nat × Nat} (to_ : Key → Nat) (ne : s ≠ d) (hs : y.outs[s]? = some (n,g)) (hd : y.outs[d]? = some (m,f))
    (room : ∀ k p, y.spot k = some (s,p) → m ≤ to_ k ∧ to_ k+(need k).size ≤ n' ∧ (need k).align ∣ to_ k ∧ (need k).align ∣ g') (more : m ≤ n') (keeps : f ∣ g')
    (order : ∀ k k' p p', y.spot k = some (s,p) → y.spot k' = some (s,p') → (need k).size ≠ 0 → (need k').size ≠ 0 → p+(need k).size ≤ p' → to_ k+(need k).size ≤ to_ k') :
    ({outs := (y.outs.set d (n',g')).set s o, spot := fun j => (y.spot j).map fun (i,p) => if i = s then (d,to_ j) else (i,p)} : Packed).Sound need := by
  have ld := (List.getElem?_eq_some_iff.mp hd).1
  constructor
  · intro j i q hj
    obtain ⟨⟨i',p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨m',f',ho,hm,hq,hf⟩ := h.room j i' p hp
    dsimp only at e ⊢
    split at e
    · rename_i same
      subst same
      cases e
      obtain ⟨_,fits,offset,aligned⟩ := room j p hp
      exact ⟨n',g',by simp [ne,ld],fits,offset,aligned⟩
    · rename_i other
      cases e
      by_cases same : d = i
      · subst same
        cases hd.symm.trans ho
        exact ⟨n',g',by simp [ne,ld],by omega,hq,Nat.dvd_trans hf keeps⟩
      · exact ⟨m',f',by simp [same,Ne.symm other,ho],hm,hq,hf⟩
  · intro j j' i q q' neq hj hj' full full'
    obtain ⟨⟨a,p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨⟨a',p'⟩,hp',e'⟩ := Option.map_eq_some_iff.mp hj'
    obtain ⟨_,_,ho,hm,_⟩ := h.room j a p hp
    obtain ⟨_,_,ho',hm',_⟩ := h.room j' a' p' hp'
    dsimp only at e e'
    split at e <;> split at e' <;> cases e <;> cases e'
    · rename_i sa sa'
      subst sa; subst sa'
      rcases h.apart j j' _ p p' neq hp hp' full full' with h | h | h
      · exact .inl (order j j' p p' hp hp' full full' h)
      · exact .inr (.inl (order j' j p' p hp' hp full' full h))
      · exact .inr (.inr h)
    · have sa : a = s := by assumption
      subst sa
      cases hd.symm.trans ho'
      have := (room j p hp).1
      exact .inr (.inl (by omega))
    · have sa' : a' = s := by assumption
      subst sa'
      cases hd.symm.trans ho
      have := (room j' p' hp').1
      exact .inl (by omega)
    · exact h.apart j j' _ _ _ neq hp hp' full full'

/-- **Room before the end.** What `moves` in section `i` goes up by `by_`, and all else there is over before it, or empty. -/
theorem Sound.shift (h : y.Sound need) {i n g start by_ n' g' : Nat} (moves : Key → Bool) (at_ : y.outs[i]? = some (n,g))
    (up : ∀ k p, y.spot k = some (i,p) → moves k = true → start ≤ p) (down : ∀ k p, y.spot k = some (i,p) → moves k = false → p+(need k).size ≤ start ∨ (need k).size = 0)
    (offset : g ∣ by_) (fits : n+by_ ≤ n') (keeps : g ∣ g') :
    ({outs := y.outs.set i (n',g'), spot := fun j => (y.spot j).map fun (o,p) => if o = i ∧ moves j = true then (o,p+by_) else (o,p)} : Packed).Sound need := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  constructor
  · intro j o q hj
    obtain ⟨⟨o',p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨m,f,ho,hm,hq,hf⟩ := h.room j o' p hp
    dsimp only at e ⊢
    split at e
    · rename_i c
      obtain ⟨rfl,c⟩ := c
      cases e
      cases at_.symm.trans ho
      exact ⟨n',g',by simp [lt],by omega,Nat.dvd_add hq (Nat.dvd_trans hf offset),Nat.dvd_trans hf keeps⟩
    · cases e
      by_cases same : i = o
      · subst same
        cases at_.symm.trans ho
        exact ⟨n',g',by simp [lt],by omega,hq,Nat.dvd_trans hf keeps⟩
      · exact ⟨m,f,by simp [same,ho],hm,hq,hf⟩
  · intro j j' o q q' ne hj hj' full full'
    obtain ⟨⟨a,p⟩,hp,e⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨⟨a',p'⟩,hp',e'⟩ := Option.map_eq_some_iff.mp hj'
    dsimp only at e e'
    have old := h.apart j j'
    split at e <;> split at e' <;> cases e <;> cases e'
    · rcases old _ p p' ne hp hp' full full' with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr h)
    · rename_i c c'
      obtain ⟨rfl,c⟩ := c
      have := up j p hp c
      have := down j' q' hp' (by simpa using c')
      exact .inr (.inl (by omega))
    · rename_i c c'
      obtain ⟨rfl,c'⟩ := c'
      have := up j' p' hp' c'
      have := down j q hp (by simpa using c)
      exact .inl (by omega)
    · exact old _ _ _ ne hp hp' full full'

/-- **Things of one size exchange places.** `j` gets the place of `from_ j`. -/
theorem Sound.exchange (h : y.Sound need) {from_ : Key → Key} (apart : ∀ j k, from_ j = from_ k → j = k)
    (same : ∀ j, (need (from_ j)).size = (need j).size ∧ ((need (from_ j)).shared = true → (need j).shared = true))
    (align : ∀ j i p n g, y.spot (from_ j) = some (i,p) → y.outs[i]? = some (n,g) → (need j).align ∣ p ∧ (need j).align ∣ g) :
    ({y with spot := fun j => y.spot (from_ j)} : Packed).Sound need := by
  constructor
  · intro j i p hj
    obtain ⟨n,g,ho,hn,_⟩ := h.room _ i p hj
    exact ⟨n,g,ho,(same j).1 ▸ hn,align j i p n g hj ho⟩
  · intro j k i p q ne hj hk full full'
    have := h.apart _ _ i p q (fun e => ne (apart j k e)) hj hk ((same j).1 ▸ full) ((same k).1 ▸ full')
    rw [(same j).1,(same k).1] at this
    exact this.imp_right fun o => o.imp_right fun s => ⟨(same j).2 s.1,(same k).2 s.2⟩

/-- **What takes the place of something equal.** Bald folds equal read-only sections: `j` gets the place of `k`. -/
theorem Sound.fold (h : y.Sound need) {j k : Key} {i p : Nat} (new : y.spot j = none) (hk : y.spot k = some (i,p)) (size : (need j).size = (need k).size)
    (align : (need j).align ∣ (need k).align) (sj : (need j).shared = true) (sk : (need k).shared = true) :
    ({y with spot := fun l => if l = j then some (i,p) else y.spot l} : Packed).Sound need := by
  obtain ⟨n,g,ho,hn,hp,hg⟩ := h.room k i p hk
  -- Whatever is apart from `k` is apart from `j`.
  have like : ∀ l o q, l ≠ j → y.spot l = some (o,q) → o = i → (need l).size ≠ 0 → (need j).size ≠ 0 →
      p+(need j).size ≤ q ∨ q+(need l).size ≤ p ∨ (need l).shared = true := by
    rintro l o q _ hl rfl full full'
    by_cases e : l = k
    · exact .inr (.inr (e ▸ sk))
    · rcases h.apart k l o p q (Ne.symm e) hk hl (size ▸ full') full with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h.2)
  constructor
  · intro l o q hl
    dsimp only at hl ⊢
    split at hl
    · rename_i e
      cases hl
      exact ⟨n,g,ho,by rw [e,size]; exact hn,e ▸ Nat.dvd_trans align hp,e ▸ Nat.dvd_trans align hg⟩
    · exact h.room l o q hl
  · intro l l' o q q' ne hl hl' full full'
    dsimp only at hl hl'
    split at hl <;> split at hl'
    · rename_i e e'; exact (ne (e.trans e'.symm)).elim
    · rename_i e e'
      cases hl
      subst e
      rcases like l' _ q' e' hl' rfl full' full with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨sj,h⟩)
    · rename_i e e'
      cases hl'
      subst e'
      rcases like l _ q e hl rfl full full' with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr ⟨h,sj⟩)
    · exact h.apart l l' o q q' ne hl hl' full full'

/-- **What Bald does to a layout** between the offsets and the addresses, one thing at a time. -/
inductive Step (need : Key → Need) (y : Packed) : Packed → Prop
  | give {k i n g p n' g'} (at_ : y.outs[i]? = some (n,g)) (after : n ≤ p) (fits : p+(need k).size ≤ n') (offset : (need k).align ∣ p) (align : (need k).align ∣ g')
      (keeps : g ∣ g') : Step need y {outs := y.outs.set i (n',g'), spot := fun j => if j = k then some (i,p) else y.spot j}
  | put {k i n g p} (at_ : y.outs[i]? = some (n,g)) (fits : p+(need k).size ≤ n) (offset : (need k).align ∣ p) (align : (need k).align ∣ g)
      (free : ∀ j q, j ≠ k → y.spot j = some (i,q) → (need j).size ≠ 0 → q+(need j).size ≤ p ∨ p+(need k).size ≤ q) :
      Step need y {y with spot := fun j => if j = k then some (i,p) else y.spot j}
  | grow {i n g n' g'} (at_ : y.outs[i]? = some (n,g)) (more : n ≤ n') (keeps : g ∣ g') : Step need y {y with outs := y.outs.set i (n',g')}
  | open_ (o) : Step need y {y with outs := y.outs ++ [o]}
  | merge {s d n g m f by_ n' g' o} (ne : s ≠ d) (hs : y.outs[s]? = some (n,g)) (hd : y.outs[d]? = some (m,f)) (after : m ≤ by_) (offset : g ∣ by_) (fits : by_+n ≤ n')
      (aligned : g ∣ g') (keeps : f ∣ g') :
      Step need y {outs := (y.outs.set d (n',g')).set s o, spot := fun j => (y.spot j).map fun (i,p) => if i = s then (d,by_+p) else (i,p)}
  | repack {s d n g m f n' g' o} (to_ : Key → Nat) (ne : s ≠ d) (hs : y.outs[s]? = some (n,g)) (hd : y.outs[d]? = some (m,f))
      (room : ∀ k p, y.spot k = some (s,p) → m ≤ to_ k ∧ to_ k+(need k).size ≤ n' ∧ (need k).align ∣ to_ k ∧ (need k).align ∣ g') (more : m ≤ n') (keeps : f ∣ g')
      (order : ∀ k k' p p', y.spot k = some (s,p) → y.spot k' = some (s,p') → (need k).size ≠ 0 → (need k').size ≠ 0 → p+(need k).size ≤ p' → to_ k+(need k).size ≤ to_ k') :
      Step need y {outs := (y.outs.set d (n',g')).set s o, spot := fun j => (y.spot j).map fun (i,p) => if i = s then (d,to_ j) else (i,p)}
  | shift {i n g start by_ n' g'} (moves : Key → Bool) (at_ : y.outs[i]? = some (n,g)) (up : ∀ k p, y.spot k = some (i,p) → moves k = true → start ≤ p)
      (down : ∀ k p, y.spot k = some (i,p) → moves k = false → p+(need k).size ≤ start ∨ (need k).size = 0) (offset : g ∣ by_) (fits : n+by_ ≤ n') (keeps : g ∣ g') :
      Step need y {outs := y.outs.set i (n',g'), spot := fun j => (y.spot j).map fun (o,p) => if o = i ∧ moves j = true then (o,p+by_) else (o,p)}
  | fold {j k i p} (new : y.spot j = none) (hk : y.spot k = some (i,p)) (size : (need j).size = (need k).size) (align : (need j).align ∣ (need k).align)
      (sj : (need j).shared = true) (sk : (need k).shared = true) : Step need y {y with spot := fun l => if l = j then some (i,p) else y.spot l}

  | exchange (from_ : Key → Key) (apart : ∀ j k, from_ j = from_ k → j = k) (same : ∀ j, (need (from_ j)).size = (need j).size ∧ ((need (from_ j)).shared = true → (need j).shared = true))
      (align : ∀ j i p n g, y.spot (from_ j) = some (i,p) → y.outs[i]? = some (n,g) → (need j).align ∣ p ∧ (need j).align ∣ g) :
      Step need y {y with spot := fun j => y.spot (from_ j)}

/-- Any number of them. -/
inductive Steps (need : Key → Need) : Packed → Packed → Prop
  | none (u : Packed) : Steps need u u
  | step {u v w : Packed} (first : Step need u v) (rest : Steps need v w) : Steps need u w

theorem Steps.sound {z : Packed} (steps : Steps need y z) (h : y.Sound need) : z.Sound need := by
  induction steps with
  | none _ => exact h
  | step first _ ih =>
    refine ih ?_
    cases first with
    | give at_ after fits offset align keeps => exact h.give at_ after fits offset align keeps
    | put at_ fits offset align free => exact h.put at_ fits offset align free
    | grow at_ more keeps => exact h.grow at_ more keeps
    | open_ o => exact h.open_ o
    | merge ne hs hd after offset fits aligned keeps => exact h.merge ne hs hd after offset fits aligned keeps
    | repack to_ ne hs hd room more keeps order => exact h.repack to_ ne hs hd room more keeps order
    | shift moves at_ up down offset fits keeps => exact h.shift moves at_ up down offset fits keeps
    | fold new hk size align sj sk => exact h.fold new hk size align sj sk
    | exchange from_ apart same align => exact h.exchange apart same align

/-- **The sections get their addresses.** Each has a multiple of its alignment, and they are apart. -/
theorem Sound.laid (h : y.Sound need) {z : Laid} (spot : z.spot = y.spot)
    (addresses : ∀ (i n g : Nat), y.outs[i]? = some (n,g) → ∃ a, z.outs[i]? = some (a,n) ∧ g ∣ a)
    (apart : z.outs.Pairwise fun s t => s.2 ≠ 0 → t.2 ≠ 0 → s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) : z.Sound need where
  room k i p hk := by
    obtain ⟨n,g,ho,hn,hp,hg⟩ := h.room k i p (spot ▸ hk)
    obtain ⟨a,ha,dvd⟩ := addresses i n g ho
    exact ⟨a,n,ha,hn,hp,Nat.dvd_trans hg dvd⟩
  outs := apart
  apart k k' i p p' ne hk hk' := h.apart k k' i p p' ne (spot ▸ hk) (spot ▸ hk')

/-- **The stage of places, from what Bald does.** The offsets are sound, only such steps follow, and then the sections get addresses. -/
theorem placed {z : Packed} {w : Laid} {x : Selected} {l : Link} {kept : Thing → Bool} (hx : x.Fits l) (hk : Kinds x l) (offsets : y.Sound need) (steps : Steps need y z)
    (spot : w.spot = z.spot) (addresses : ∀ (i n g : Nat), z.outs[i]? = some (n,g) → ∃ a, w.outs[i]? = some (a,n) ∧ g ∣ a)
    (apart : w.outs.Pairwise fun s t => s.2 ≠ 0 → t.2 ≠ 0 → s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1)
    (needs : Needs x l w need) (keeps : ∀ t, (∃ v, Stands x l w.assigned t v) ↔ kept t = true) {rows : List (Member × Nat)} (order : Rows x l w kept rows)
    (tables : ∀ t ∈ (l.tablesOf kept).toList, (∃ m ∈ t.2, kept (.part m.file m.number) = true) → ∀ m ∈ t.2, kept (.part m.file m.number) = true)
    (base : ∀ name a, w.made.lookup name = some a → (name = l.options.machine.decorate "__ImageBase" ∨ name = "__image_base__") → a = 0) :
    w.assigned.Fits x l (w.image x l) ∧ Places l kept (w.image x l) :=
  Laid.placed hx hk ((steps.sound offsets).laid spot addresses apart) needs keeps (order.lined tables) base

end Packed
end PeLink.Meaning

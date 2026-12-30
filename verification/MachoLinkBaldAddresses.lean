/-! Addresses in Bald's Mach-O images: atoms lie in output sections, and these in segments. Merging and layout are proved apart, in the plain terms of this
file, and `Laid` joins them. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald

/-- An atom in an output section: its object and section, where it starts, how much room it has, and which remainder its address has to leave when divided by
`2^align`. -/
structure Part where
  object : Nat
  index : Nat
  offset : Nat
  room : Nat
  modulus : Nat
  align : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The atoms of an output section** with `size` bytes and an address that is a multiple of `2^align`: each has a seat that suits it, behind the one before. -/
structure Packed (size align : Nat) (l : List Part) : Prop where
  inside : ∀ x ∈ l, x.offset+x.room ≤ size
  order : l.Pairwise fun x y => x.offset+x.room ≤ y.offset
  seated : ∀ x ∈ l, x.offset%2^x.align = x.modulus%2^x.align
  coarse : ∀ x ∈ l, x.align ≤ align

theorem Packed.none {size align : Nat} : Packed size align [] := ⟨by simp,.nil,by simp,by simp⟩

/-- Layout can add room at the end, and ask for more alignment. -/
theorem Packed.grow {size align size' align' : Nat} {l : List Part} (h : Packed size align l) (more : size ≤ size') (coarser : align ≤ align') : Packed size' align' l :=
  ⟨fun x m => Nat.le_trans (h.inside x m) more,h.order,h.seated,fun x m => Nat.le_trans (h.coarse x m) coarser⟩

/-- An atom goes to the end. -/
theorem Packed.add {size align size' align' : Nat} {l : List Part} (h : Packed size align l) {x : Part} (behind : size ≤ x.offset) (fits : x.offset+x.room ≤ size')
    (seat : x.offset%2^x.align = x.modulus%2^x.align) (coarse : x.align ≤ align') (coarser : align ≤ align') : Packed size' align' (l ++ [x]) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y m
    rcases List.mem_append.mp m with m | m
    · have := h.inside y m; omega
    · obtain rfl := List.mem_singleton.mp m; exact fits
  · refine List.pairwise_append.mpr ⟨h.order,List.pairwise_singleton ..,fun y m z n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    exact Nat.le_trans (h.inside y m) behind
  · intro y m
    rcases List.mem_append.mp m with m | m
    · exact h.seated y m
    · obtain rfl := List.mem_singleton.mp m; exact seat
  · intro y m
    rcases List.mem_append.mp m with m | m
    · exact Nat.le_trans (h.coarse y m) coarser
    · obtain rfl := List.mem_singleton.mp m; exact coarse

/-- An output section: where it is, its size and alignment, whether the file has its bytes, and its atoms. -/
structure Band where
  address : Nat
  size : Nat
  align : Nat
  zeros : Bool
  parts : List Part
  deriving Repr, Inhabited

/-- **The output sections of a segment** between two addresses, each aligned and behind the one before. The file has bytes for them up to `filled`. -/
structure Stacked (start stop filled : Nat) (l : List Band) : Prop where
  inside : ∀ s ∈ l, start ≤ s.address ∧ s.address+s.size ≤ stop
  order : l.Pairwise fun s t => s.address+s.size ≤ t.address
  aligned : ∀ s ∈ l, s.address%2^s.align = 0
  stored : ∀ s ∈ l, s.zeros = false → s.address+s.size ≤ filled
  ends : start ≤ filled ∧ filled ≤ stop

/-- Segments behind each other are one, as far as addresses go. -/
theorem Stacked.join {a b c d f g : Nat} {l m : List Band} (h : Stacked a b f l) (k : Stacked c d g m) (after : b ≤ c) :
    (∀ s ∈ l ++ m, a ≤ s.address ∧ s.address+s.size ≤ d) ∧ (l ++ m).Pairwise (fun s t => s.address+s.size ≤ t.address) ∧ ∀ s ∈ l ++ m, s.address%2^s.align = 0 := by
  have := h.ends
  have := k.ends
  refine ⟨?_,List.pairwise_append.mpr ⟨h.order,k.order,fun s hs t ht => ?_⟩,?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · have := h.inside s hs; omega
    · have := k.inside s hs; omega
  · have := h.inside s hs; have := k.inside t ht; omega
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h.aligned s hs
    · exact k.aligned s hs

/-- **The output sections of an image**, however they are divided into segments. -/
structure Arranged (l : List Band) : Prop where
  order : l.Pairwise fun s t => s.address+s.size ≤ t.address
  aligned : ∀ s ∈ l, s.address%2^s.align = 0
  packed : ∀ s ∈ l, Packed s.size s.align s.parts

/-- An atom's address leaves the remainder that it asks for. -/
theorem Arranged.seat {l : List Band} (h : Arranged l) {s : Band} (hs : s ∈ l) {x : Part} (hx : x ∈ s.parts) : (s.address+x.offset)%2^x.align = x.modulus%2^x.align := by
  have p := h.packed s hs
  obtain ⟨c,c_⟩ := Nat.pow_dvd_pow 2 (p.coarse x hx)
  have zero : s.address%2^x.align = 0 := by
    rw [← Nat.mod_mod_of_dvd _ ⟨c,c_⟩,h.aligned s hs]; exact Nat.zero_mod _
  rw [Nat.add_mod,zero,Nat.zero_add,Nat.mod_mod,p.seated x hx]

/-- Of two different things in a list that is in order, one comes first. -/
theorem sorted {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {i j : Nat} {x y : α} (hx : l[i]? = some x) (hy : l[j]? = some y) (ne : i ≠ j) :
    R x y ∨ R y x := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact .inl (h i j li lj lt)
  · exact .inr (h j i lj li lt)

/-- **No two atoms share a byte.** `s` and `t` are the sections `i` and `j`, and `x` and `y` their atoms `m` and `n`. -/
theorem Arranged.apart {l : List Band} (h : Arranged l) {i j m n : Nat} {s t : Band} {x y : Part} (hs : l[i]? = some s) (ht : l[j]? = some t)
    (hx : s.parts[m]? = some x) (hy : t.parts[n]? = some y) (ne : (i,m) ≠ (j,n)) :
    s.address+x.offset+x.room ≤ t.address+y.offset ∨ t.address+y.offset+y.room ≤ s.address+x.offset := by
  have ps := h.packed s (List.mem_of_getElem? hs)
  have pt := h.packed t (List.mem_of_getElem? ht)
  have ix := ps.inside x (List.mem_of_getElem? hx)
  have iy := pt.inside y (List.mem_of_getElem? hy)
  by_cases same : i = j
  · subst same
    obtain rfl := Option.some.inj (hs.symm.trans ht)
    rcases sorted ps.order hx hy (fun e => ne (by rw [e])) with o | o <;> omega
  · rcases sorted h.order hs ht same with o | o <;> omega

#print axioms Packed.add
#print axioms Packed.grow
#print axioms Stacked.join
#print axioms Arranged.seat
#print axioms Arranged.apart

end MachoLink.Bald

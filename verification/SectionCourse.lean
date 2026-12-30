/-! **What later steps leave of an output section.** Bald first gives each output section its inputs, one after the other. Then other steps change the sections: they add
tentative definitions, copies of a library's variables, the linker's own tables, and more. This module says which changes leave room for the inputs, all moved by one distance,
and that such steps follow each other. It speaks of plain numbers, so that proofs about differently translated Rust can share it.

It says nothing about where Bald's table has the inputs. That they really are `shift` bytes further on, in the same order, is another fact, which `BinRooms` assumes (`Stands`).
A sort is not such a step: the steps start from the size that a section has after it. -/
namespace SectionCourse

/-- What the steps say of an output section. -/
structure Sec where
  name : List Nat
  size : Nat
  align : Nat
  flags : Nat
  type : Nat

/-- The section `t` has room for all that `s` held, `shift` bytes further on, and has its name and kind. -/
structure Grown (s t : Sec) (shift : Nat) : Prop where
  name : t.name = s.name
  size : shift + s.size ≤ t.size
  shift : s.align ∣ shift
  align : s.align ∣ t.align ∧ (s.align ≠ 0 → t.align ≠ 0)
  /-- Written, loaded, executed, thread-local. -/
  flags : ∀ i ∈ [0,1,2,10], t.flags.testBit i = s.flags.testBit i
  /-- A step can store the zeros of a section, but it doesn't drop bytes. -/
  zero : t.type = 8 → s.type = 8
  note : s.type = 7 → t.type = 7

theorem Grown.same (s : Sec) : Grown s s 0 := ⟨rfl,by omega,Nat.dvd_zero _,⟨Nat.dvd_refl _,id⟩,fun _ _ => rfl,id,id⟩

theorem Grown.trans {s t u : Sec} {c d : Nat} (h : Grown s t c) (g : Grown t u d) : Grown s u (d+c) where
  name := g.name.trans h.name
  size := by have := h.size; have := g.size; omega
  shift := Nat.dvd_add (Nat.dvd_trans h.align.1 g.shift) h.shift
  align := ⟨Nat.dvd_trans h.align.1 g.align.1,fun z => g.align.2 (h.align.2 z)⟩
  flags i m := (g.flags i m).trans (h.flags i m)
  zero z := h.zero (g.zero z)
  note n := g.note (h.note n)

/-- Sections keep their numbers, and new ones have names in `new`. `shift` says how far on each section has the room for its contents. -/
structure Step (a b : List Sec) (shift : Nat → Nat) (new : List (List Nat)) : Prop where
  kept : ∀ (k : Nat) s, a[k]? = some s → ∃ t, b[k]? = some t ∧ Grown s t (shift k)
  new : ∀ (k : Nat) t, a.length ≤ k → b[k]? = some t → t.name ∈ new

theorem Step.same (a : List Sec) : Step a a (fun _ => 0) [] :=
  ⟨fun _ s h => ⟨s,h,.same s⟩,fun _ _ le h => absurd (List.getElem?_eq_some_iff.mp h).1 (by omega)⟩

/-- **Steps follow each other.** -/
theorem Step.trans {a b c : List Sec} {f g : Nat → Nat} {l k : List (List Nat)} (h : Step a b f l) (h' : Step b c g k) : Step a c (fun n => g n + f n) (l++k) where
  kept n s at_ := by
    obtain ⟨t,there,one⟩ := h.kept n s at_
    obtain ⟨u,last,two⟩ := h'.kept n t there
    exact ⟨u,last,one.trans two⟩
  new n u le at_ := by
    by_cases lt : n < b.length
    · obtain ⟨v,last,two⟩ := h'.kept n _ (List.getElem?_eq_getElem lt)
      obtain rfl := Option.some.inj (last.symm.trans at_)
      rw [two.name]
      exact List.mem_append_left _ (h.new n _ le (List.getElem?_eq_getElem lt))
    · exact List.mem_append_right _ (h'.new n u (by omega) at_)

/-- **A name stays free** if no section has it and no step adds it. -/
theorem Step.fresh {a b : List Sec} {f : Nat → Nat} {l : List (List Nat)} (h : Step a b f l) {n : List Nat} (free : ∀ s ∈ a, s.name ≠ n) (other : n ∉ l) : ∀ t ∈ b, t.name ≠ n := by
  intro t m e
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
  by_cases lt : k < a.length
  · obtain ⟨u,there,g⟩ := h.kept k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (there.symm.trans at_)
    exact free _ (List.getElem_mem lt) (g.name.symm.trans e)
  · exact other (e ▸ h.new k t (by omega) at_)

/-! ## Inputs that wait for the linker's own bytes

Some sections hold both inputs and bytes of the linker, such as `.bss` with copies of variables. Bald sets the inputs aside, lets the linker's bytes start at zero, and then puts
the inputs behind them. -/

/-- The inputs of section `at_` that wait. -/
structure Hosted where
  at_ : Nat
  size : Nat
  align : Nat

def up (n a : Nat) : Nat := (n+a-1)/a*a

theorem up_ge (n : Nat) {a : Nat} (pos : 0 < a) : n ≤ up n a := by
  unfold up
  have whole := Nat.div_add_mod (n+a-1) a
  have less := Nat.mod_lt (n+a-1) pos
  rw [Nat.mul_comm a] at whole
  omega

/-- The sections in `h` are empty now, and the others as they were. -/
structure Aside (a b : List Sec) (h : List Hosted) : Prop where
  length : b.length = a.length
  held : ∀ x ∈ h, ∃ s, a[x.at_]? = some s ∧ x.size = s.size ∧ x.align = max s.align 1 ∧ b[x.at_]? = some {s with size := 0}
  other : ∀ k, (∀ x ∈ h, x.at_ ≠ k) → b[k]? = a[k]?

/-- The inputs in `h` stand behind what their sections hold. A table of the linker's own gives its section its type, which is neither a note nor without bytes. -/
structure After (b c : List Sec) (h : List Hosted) : Prop where
  length : c.length = b.length
  behind : ∀ x ∈ h, ∀ t, b[x.at_]? = some t → ∃ u, c[x.at_]? = some u ∧ u.name = t.name ∧ u.size = up t.size x.align + x.size ∧ u.align = max t.align x.align ∧ u.flags = t.flags ∧
    (u.type = t.type ∨ u.type ≠ 8 ∧ u.type ≠ 7)
  other : ∀ k, (∀ x ∈ h, x.at_ ≠ k) → c[k]? = b[k]?

private theorem powers {a b : Nat} (ha : ∃ i, a = 2^i) (hb : ∃ i, b = 2^i) : a ∣ max b a ∧ b ∣ max b a := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rcases Nat.le_total i j with le | le
  · have := Nat.pow_le_pow_right (n := 2) (by decide) le
    rw [Nat.max_eq_left this]
    exact ⟨Nat.pow_dvd_pow 2 le,Nat.dvd_refl _⟩
  · have := Nat.pow_le_pow_right (n := 2) (by decide) le
    rw [Nat.max_eq_right this]
    exact ⟨Nat.dvd_refl _,Nat.pow_dvd_pow 2 le⟩

/-- How far the inputs of section `k` move: behind the linker's bytes, which `b` has. -/
def behind (h : List Hosted) (b : List Sec) (k : Nat) : Nat :=
  match h.find? (·.at_ == k), b[k]? with
  | some x, some t => up t.size x.align
  | _, _ => 0

/-- **Setting inputs aside is one step** together with what the linker adds and with putting them back. `mid` is what the linker does in between.
Alignments are powers of two, and no notes are in the section of a table that isn't one. -/
theorem hosted {a b c d : List Sec} {h : List Hosted} {f : Nat → Nat} {l : List (List Nat)} (aside : Aside a b h) (mid : Step b c f l) (after : After c d h)
    (power : ∀ s ∈ a, ∃ i, s.align = 2^i) (power' : ∀ t ∈ c, ∃ i, t.align = 2^i)
    (notes : ∀ x ∈ h, ∀ s u, a[x.at_]? = some s → d[x.at_]? = some u → s.type = 7 → u.type = 7) :
    Step a d (fun k => if (h.any (·.at_ == k)) then behind h c k else f k) l where
  kept k s at_ := by
    by_cases mem : ∃ x ∈ h, x.at_ = k
    · have found : (h.find? (·.at_ == k)).isSome := List.find?_isSome.mpr (by simpa using mem)
      obtain ⟨x,is⟩ := Option.isSome_iff_exists.mp found
      have mx := List.mem_of_find?_eq_some is
      have e : x.at_ = k := by simpa using List.find?_some is
      have any_ : h.any (·.at_ == k) = true := List.any_eq_true.mpr ⟨x,mx,by simp [e]⟩
      obtain ⟨s',there,size,align,empty⟩ := aside.held x mx
      subst e
      obtain rfl := Option.some.inj (there.symm.trans at_)
      obtain ⟨t,now,g⟩ := mid.kept _ _ empty
      obtain ⟨u,last,name,size',align',flags,type_⟩ := after.behind x mx t now
      obtain ⟨i,ei⟩ := power s' (List.mem_of_getElem? at_)
      have one : x.align = s'.align := by rw [align]; exact Nat.max_eq_left (ei ▸ Nat.pow_pos (by decide))
      have ps := powers (a := x.align) (b := t.align) ⟨i,one.trans ei⟩ (power' t (List.mem_of_getElem? now))
      refine ⟨u,last,?_⟩
      show Grown s' u (if h.any (·.at_ == x.at_) = true then behind h c x.at_ else f x.at_)
      rw [ite_eq_left any_]
      unfold behind
      rw [is,now]
      show Grown s' u (up t.size x.align)
      refine ⟨name.trans g.name,by rw [size',size]; exact Nat.le_refl _,?_,⟨?_,fun _ => ?_⟩,fun i m => ?_,fun z => ?_,notes x mx s' u at_ last⟩
      · rw [← one]; exact Nat.dvd_mul_left _ _
      · rw [align',← one]; exact ps.1
      · rw [align',one,ei]; have : 0 < 2^i := Nat.pow_pos (by decide); omega
      · rw [flags]; exact g.flags i m
      · rcases type_ with same | no
        · exact g.zero (same ▸ z)
        · exact absurd z no.1
    · have out : ∀ x ∈ h, x.at_ ≠ k := fun x m e => mem ⟨x,m,e⟩
      have any_ : h.any (·.at_ == k) = false := List.any_eq_false.mpr fun x m => by simpa using out x m
      obtain ⟨t,now,g⟩ := mid.kept k s ((aside.other k out).trans at_)
      refine ⟨t,(after.other k out).trans now,?_⟩
      show Grown s t (if h.any (·.at_ == k) = true then behind h c k else f k)
      rw [any_]; exact g
  new k u le at_ := by
    have out : ∀ x ∈ h, x.at_ ≠ k := fun x m e => by
      obtain ⟨_,there,_⟩ := aside.held x m
      have := (List.getElem?_eq_some_iff.mp there).1
      omega
    exact mid.new k u (by rw [aside.length]; exact le) ((after.other k out).symm.trans at_)

/-- A name that no section has stays free while the inputs wait. -/
theorem Aside.fresh {a b : List Sec} {h : List Hosted} (aside : Aside a b h) {n : List Nat} (free : ∀ s ∈ a, s.name ≠ n) : ∀ t ∈ b, t.name ≠ n := by
  intro t m
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
  by_cases mem : ∃ x ∈ h, x.at_ = k
  · obtain ⟨x,mx,rfl⟩ := mem
    obtain ⟨s,there,-,-,now⟩ := aside.held x mx
    obtain rfl := Option.some.inj (now.symm.trans at_)
    exact free s (List.mem_of_getElem? there)
  · rw [aside.other k fun x mx e => mem ⟨x,mx,e⟩] at at_
    exact free t (List.mem_of_getElem? at_)

/-! ## All steps of an ordinary link -/

/-- What Bald's driver does to the output sections of a link in GNU mode without a linker script, from the binners to the order of the sections. The linker first adds merged
sections and tentative definitions (`early`). Then the inputs in `held` wait while it makes its own tables, notes, unwind records and copies (`made`). Last, it stores some zeros. -/
structure Course (binned early emptied made shown final : List Sec) (held : List Hosted) (f g u : Nat → Nat) (new own : List (List Nat)) : Prop where
  first : Step binned early f new
  aside : Aside early emptied held
  tables : Step emptied made g own
  after : After made shown held
  zeros : Step shown final u []
  power : (∀ s ∈ early, ∃ i, s.align = 2^i) ∧ ∀ t ∈ made, ∃ i, t.align = 2^i
  notes : ∀ x ∈ held, ∀ s u, early[x.at_]? = some s → shown[x.at_]? = some u → s.type = 7 → u.type = 7

variable {binned early emptied made shown final : List Sec} {held : List Hosted} {f g u : Nat → Nat} {new own : List (List Nat)}

/-- **The whole course is one step.** Each section has room for all its inputs at one distance, and each new section is one that the linker makes. -/
theorem Course.whole (c : Course binned early emptied made shown final held f g u new own) :
    Step binned final (fun k => u k + ((if held.any (·.at_ == k) then behind held made k else g k) + f k)) (new++own) := by
  have h := (c.first.trans (hosted c.aside c.tables c.after c.power.1 c.power.2 c.notes)).trans c.zeros
  rwa [List.append_nil] at h

/-- **The tables find their names free**, if no section of the binners has them and nothing earlier makes such a section. -/
theorem Course.free (c : Course binned early emptied made shown final held f g u new own) {n : List Nat} (free : ∀ s ∈ binned, s.name ≠ n) (other : n ∉ new) :
    ∀ s ∈ emptied, s.name ≠ n := c.aside.fresh (c.first.fresh free other)

/-! ## An example

A program with 12 bytes of zeros of its own and a copy of a variable of 20 bytes, with a new section `.got`. -/

private def bss (size : Nat) : Sec := ⟨[46,98,115,115],size,4,3,8⟩
private def got : Sec := ⟨[46,103,111,116],8,8,3,1⟩

/-- The input of `.bss` waits, the copy and `.got` are made, and the input goes behind the copy, to offset 20. Nothing comes earlier, and no zeros are stored. -/
theorem course : Course [bss 12] [bss 12] [bss 0] [{bss 20 with align := 32},got] [{bss 32 with align := 32},got] [{bss 32 with align := 32},got] [⟨0,12,4⟩]
    (fun _ => 0) (fun _ => 0) (fun _ => 0) [] [got.name] where
  first := .same _
  aside := ⟨rfl,by intro x m; cases List.mem_singleton.mp m; exact ⟨_,rfl,rfl,rfl,rfl⟩,fun k o => by
    match k with
    | 0 => exact absurd rfl (o _ (List.mem_singleton.mpr rfl))
    | k+1 => rfl⟩
  tables := by
    refine ⟨fun k s h => ?_,fun k t le h => ?_⟩
    · match k with
      | 0 => cases h; exact ⟨_,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide⟩
      | k+1 => cases h
    · match k with
      | 0 => simp at le
      | 1 => cases h; simp
      | k+2 => cases h
  after := ⟨rfl,by intro x m t at_; cases List.mem_singleton.mp m; cases at_; exact ⟨_,rfl,rfl,rfl,rfl,rfl,.inl rfl⟩,fun k o => by
    match k with
    | 0 => exact absurd rfl (o _ (List.mem_singleton.mpr rfl))
    | k+1 => rfl⟩
  zeros := .same _
  power := ⟨by intro s m; cases List.mem_singleton.mp m; exact ⟨2,rfl⟩,
    by intro s m; rcases List.mem_cons.mp m with rfl|m; exact ⟨5,rfl⟩; cases List.mem_singleton.mp m; exact ⟨3,rfl⟩⟩
  notes := by intro x m s u hs _ n; cases List.mem_singleton.mp m; cases hs; cases n

/-- So the input of `.bss` moves by 20 bytes, and no section was called `.got` before Bald made one. -/
theorem copied : Grown (bss 12) {bss 32 with align := 32} 20 ∧ ∀ s ∈ [bss 0], s.name ≠ got.name := by
  refine ⟨?_,course.free (by intro s m; cases List.mem_singleton.mp m; decide) (by simp)⟩
  obtain ⟨t,is,g⟩ := course.whole.kept 0 _ rfl
  cases is
  simpa [behind,up,bss] using g

#print axioms course
#print axioms copied
#print axioms up_ge
#print axioms Step.trans
#print axioms Step.fresh
#print axioms hosted
#print axioms Course.whole
#print axioms Course.free
end SectionCourse

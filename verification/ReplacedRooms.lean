import ReplacedLink

/-! Why the places that a patch chooses are free (`ReplacedLink.Free`).

A patch lays out the changed objects one after the other. Each section, and each jump that a moved function leaves, gets its
bytes in one of a few ways (`Claims`). The proofs about the shipped Rust say what each way promises. Here they give together
that no byte has two owners.

What a patch can use is of two kinds. The objects that it lays out again leave their old ranges (`named` where the address of a
global name is in it, `plain` otherwise), and its own segments have unused ends (`spare`). A section whose place means something,
such as an array of initializers, goes to that place (`fixed`). -/
namespace ReplacedRooms

/-- Addresses from `start` up to `stop`. -/
structure Span where
  start : Nat
  stop : Nat

def Apart (a b : Span) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start
/-- `a` is inside of `b`. -/
def Within (a b : Span) : Prop := b.start ≤ a.start ∧ a.stop ≤ b.stop

theorem Apart.symm {a b : Span} (h : Apart a b) : Apart b a := h.elim .inr .inl
theorem Apart.within {a b c d : Span} (h : Apart b d) (x : Within a b) (y : Within c d) : Apart a c := by
  unfold Apart Within at *; omega

/-- What the objects leave, by object, and the segments' unused ends. **Assumed** of the records in the cache and in the state of the
last patch: a range without a name in it is apart from every other range, and the unused ends are apart from all ranges and from each
other. Ranges with names can overlap: functions that moved together each record the rest of their old section as their room. The
fixed places, by object and section, are apart from each other and from all of these. -/
structure Land where
  named : List Span
  plain : Nat → List Span
  spare : List Span
  own : ∀ k, (plain k).Pairwise Apart
  others : ∀ j k, j ≠ k → ∀ a ∈ plain j, ∀ b ∈ plain k, Apart a b
  between : ∀ k, ∀ a ∈ plain k, ∀ b ∈ named, Apart a b
  ends : spare.Pairwise Apart
  beyond : ∀ s ∈ spare, (∀ a ∈ named, Apart a s) ∧ ∀ k, ∀ a ∈ plain k, Apart a s
  fixed : Nat → Nat → Option Span
  alone : ∀ j i k n a b, fixed j i = some a → fixed k n = some b → j ≠ k ∨ i ≠ n → Apart a b
  aside : ∀ k i a, fixed k i = some a → (∀ r ∈ named, Apart a r) ∧ (∀ j, ∀ r ∈ plain j, Apart a r) ∧ ∀ r ∈ spare, Apart a r

/-- While an object is laid out: what was claimed, which old places of the object are left, what is left of each segment, and up to
which section the object has its fixed places. -/
structure State where
  object : Nat
  claimed : List Span
  free : List Span
  unused : List Span
  next : Nat

/-- One claim, of the bytes `c`. -/
inductive Claims (l : Land) : State → Span → State → Prop
  /-- The section stays where its names are, or a jump is left there: one old range with a name in it has all of the bytes,
  and nothing claimed before meets them (`StaysPut.stays_known`, `TakenSpans.meets_exact`). -/
  | stays (s c) (r) (old : r ∈ l.named) (within : Within c r) (clear : ∀ u ∈ s.claimed, Apart c u) :
      Claims l s c { s with claimed := c :: s.claimed }
  /-- The section goes to an old place of its object without a name, which it cuts (`OwnRooms.taken`). -/
  | again (s c) (r) (free' : List Span) (old : r ∈ s.free) (within : Within c r)
      (cut : ∀ x ∈ free', (x ∈ s.free ∧ Apart x r) ∨ (Within x r ∧ c.stop ≤ x.start)) (apart : free'.Pairwise Apart) :
      Claims l s c { s with claimed := c :: s.claimed, free := free' }
  /-- The section goes to the unused end of a segment, which starts behind it then (`LinkAllocation.Extracted.appendExact`). The
  thread-local block goes to the last bytes there, and `left` ends before it (`LinkAllocation.Extracted.tail`). -/
  | fresh (s c) (before after : List Span) (r left) (is : s.unused = before ++ r :: after) (within : Within c r) (less : Within left r)
      (clear : Apart left c) : Claims l s c { s with claimed := c :: s.claimed, unused := before ++ left :: after }
  /-- The section has a place that means something (`ordered` in `bald-elf-replace-plan`). The sections come in order. -/
  | fixed (s c i) (mine : l.fixed s.object i = some c) (order : s.next ≤ i) :
      Claims l s c { s with claimed := c :: s.claimed, next := i + 1 }

/-- The claims for one object after the other, from the first. -/
inductive Lays (l : Land) : State → Prop
  | start : Lays l ⟨0,[],l.plain 0,l.spare,0⟩
  | claim {s c t} (so : Lays l s) (one : Claims l s c t) : Lays l t
  /-- The next object has its own places (`bald_elf_replace_own::places` leaves out those with a name). -/
  | next {s} (so : Lays l s) : Lays l { s with object := s.object + 1, free := l.plain (s.object + 1), next := 0 }

/-- Where a claim can be. -/
def Home (l : Land) (s : State) (u : Span) : Prop :=
  (∃ r ∈ l.named, Within u r) ∨ (∃ j ≤ s.object, ∃ r ∈ l.plain j, Within u r) ∨ (∃ r ∈ l.spare, Within u r) ∨
    ∃ j i, l.fixed j i = some u ∧ (j < s.object ∨ j = s.object ∧ i < s.next)

structure Tidy (l : Land) (s : State) : Prop where
  apart : s.claimed.Pairwise Apart
  home : ∀ u ∈ s.claimed, Home l s u
  free : s.free.Pairwise Apart
  own : ∀ f ∈ s.free, ∃ r ∈ l.plain s.object, Within f r
  left : ∀ f ∈ s.free, ∀ u ∈ s.claimed, Apart f u
  ends : s.unused.Pairwise Apart
  spare : ∀ x ∈ s.unused, ∃ r ∈ l.spare, Within x r
  unused : ∀ x ∈ s.unused, ∀ u ∈ s.claimed, Apart x u

theorem within_refl (a : Span) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
theorem Within.trans {a b c : Span} (x : Within a b) (y : Within b c) : Within a c := by unfold Within at *; omega

theorem Claims.tidy {l : Land} {s t : State} {c : Span} (h : Tidy l s) (one : Claims l s c t) : Tidy l t := by
  cases one with
  | stays r old within clear =>
    refine ⟨List.pairwise_cons.mpr ⟨clear,h.apart⟩,?_,h.free,h.own,?_,h.ends,h.spare,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl ⟨r,old,within⟩
      · exact h.home u hu
    · intro f hf u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨q,hq,wq⟩ := h.own f hf
        exact (l.between _ q hq r old).within wq within
      · exact h.left f hf u hu
    · intro x hx u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨q,hq,wq⟩ := h.spare x hx
        exact (((l.beyond q hq).1 r old).within within wq).symm
      · exact h.unused x hx u hu
  | again r free' old within cut apart =>
    obtain ⟨q,hq,wq⟩ := h.own r old
    refine ⟨List.pairwise_cons.mpr ⟨fun u hu => (h.left r old u hu).within within (within_refl u),h.apart⟩,?_,apart,?_,?_,h.ends,h.spare,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr (.inl ⟨s.object,Nat.le_refl _,q,hq,within.trans wq⟩)
      · exact h.home u hu
    · intro f hf
      rcases cut f hf with ⟨m,_⟩ | ⟨w,_⟩
      · exact h.own f m
      · exact ⟨q,hq,w.trans wq⟩
    · intro f hf u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rcases cut f hf with ⟨_,a⟩ | ⟨_,b⟩
        · exact a.within (within_refl f) within
        · exact .inr b
      · rcases cut f hf with ⟨m,_⟩ | ⟨w,_⟩
        · exact h.left f m u hu
        · exact (h.left r old u hu).within w (within_refl u)
    · intro x hx u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨p,hp,wp⟩ := h.spare x hx
        exact (((l.beyond p hp).2 _ q hq).within (within.trans wq) wp).symm
      · exact h.unused x hx u hu
  | fresh before after r left is within less clear =>
    have mem : r ∈ s.unused := by rw [is]; simp
    have there : ∀ x ∈ before ++ left :: after, x = left ∨ (x ∈ s.unused ∧ Apart x r) := by
      intro x hx
      have ends := h.ends
      rw [is,List.pairwise_append,List.pairwise_cons] at ends
      rcases List.mem_append.mp hx with hx | hx
      · exact .inr ⟨by rw [is]; simp [hx],ends.2.2 x hx r (by simp)⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl rfl
        · exact .inr ⟨by rw [is]; simp [hx],(ends.2.1.1 x hx).symm⟩
    obtain ⟨q,hq,wq⟩ := h.spare r mem
    refine ⟨List.pairwise_cons.mpr ⟨fun u hu => (h.unused r mem u hu).within within (within_refl u),h.apart⟩,?_,h.free,h.own,?_,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr (.inr (.inl ⟨q,hq,within.trans wq⟩))
      · exact h.home u hu
    · intro f hf u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨p,hp,wp⟩ := h.own f hf
        exact ((l.beyond q hq).2 _ p hp).within wp (within.trans wq)
      · exact h.left f hf u hu
    · have ends := h.ends
      rw [is,List.pairwise_append,List.pairwise_cons] at ends
      refine List.pairwise_append.mpr ⟨ends.1,List.pairwise_cons.mpr ⟨fun x hx => (ends.2.1.1 x hx).within less (within_refl x),ends.2.1.2⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (ends.2.2 x hx r (by simp)).within (within_refl x) less
      · exact ends.2.2 x hx y (by simp [hy])
    · intro x hx
      rcases there x hx with rfl | ⟨m,_⟩
      · exact ⟨q,hq,less.trans wq⟩
      · exact h.spare x m
    · intro x hx u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rcases there x hx with rfl | ⟨_,a⟩
        · exact clear
        · exact a.within (within_refl x) within
      · rcases there x hx with e | ⟨m,_⟩
        · exact e ▸ (h.unused r mem u hu).within less (within_refl u)
        · exact h.unused x m u hu
  | fixed i mine order =>
    obtain ⟨names,plains,spares⟩ := l.aside _ _ _ mine
    have ends : ∀ u ∈ s.claimed, Apart c u := by
      intro u hu
      rcases h.home u hu with ⟨r,hr,w⟩ | ⟨j,_,r,hr,w⟩ | ⟨r,hr,w⟩ | ⟨j,n,is,before⟩
      · exact (names r hr).within (within_refl c) w
      · exact (plains j r hr).within (within_refl c) w
      · exact (spares r hr).within (within_refl c) w
      · exact l.alone _ _ _ _ _ _ mine is (by omega)
    refine ⟨List.pairwise_cons.mpr ⟨ends,h.apart⟩,?_,h.free,h.own,?_,h.ends,h.spare,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr (.inr (.inr ⟨s.object,i,mine,.inr ⟨rfl,Nat.lt_succ_self i⟩⟩))
      · rcases h.home u hu with h | h | h | ⟨j,n,is,before⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr ⟨j,n,is,by simp only; omega⟩))
    · intro f hf u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨q,hq,wq⟩ := h.own f hf
        exact ((plains _ q hq).within (within_refl u) wq).symm
      · exact h.left f hf u hu
    · intro x hx u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨q,hq,wq⟩ := h.spare x hx
        exact ((spares q hq).within (within_refl u) wq).symm
      · exact h.unused x hx u hu

theorem Lays.tidy {l : Land} {s : State} (h : Lays l s) : Tidy l s := by
  induction h with
  | start =>
    exact ⟨.nil,by simp,l.own 0,fun f hf => ⟨f,hf,within_refl f⟩,by simp,l.ends,fun x hx => ⟨x,hx,within_refl x⟩,by simp⟩
  | claim _ one ih => exact one.tidy ih
  | @next s _ ih =>
    refine ⟨ih.apart,?_,l.own _,fun f hf => ⟨f,hf,within_refl f⟩,?_,ih.ends,ih.spare,ih.unused⟩
    · intro u hu
      rcases ih.home u hu with h | ⟨j,le,h⟩ | h | ⟨j,n,is,before⟩
      · exact .inl h
      · exact .inr (.inl ⟨j,Nat.le_succ_of_le le,h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨j,n,is,by simp only; omega⟩))
    · intro f hf u hu
      rcases ih.home u hu with ⟨r,hr,w⟩ | ⟨j,le,r,hr,w⟩ | ⟨r,hr,w⟩ | ⟨j,n,is,_⟩
      · exact (l.between _ f hf r hr).within (within_refl f) w
      · exact (l.others _ _ (by omega) f hf r hr).within (within_refl f) w
      · exact ((l.beyond r hr).2 _ f hf).within (within_refl f) w
      · exact ((l.aside _ _ _ is).2.1 _ f hf).symm

/-- **No byte has two owners.** What the patch claimed is apart, and it is apart from everything that is outside of the old
ranges of the objects laid out, of the unused ends of the patch's segments and of the fixed places, which is all that stays. -/
theorem claimed_free {l : Land} {s : State} (h : Lays l s) : s.claimed.Pairwise Apart ∧
    ∀ x : Span, (∀ r ∈ l.named, Apart x r) → (∀ k, ∀ r ∈ l.plain k, Apart x r) → (∀ r ∈ l.spare, Apart x r) →
      (∀ k i r, l.fixed k i = some r → Apart x r) → ∀ u ∈ s.claimed, Apart x u := by
  refine ⟨h.tidy.apart,fun x a b c d u hu => ?_⟩
  rcases h.tidy.home u hu with ⟨r,hr,w⟩ | ⟨j,_,r,hr,w⟩ | ⟨r,hr,w⟩ | ⟨j,i,is,_⟩
  · exact (a r hr).within (within_refl x) w
  · exact (b j r hr).within (within_refl x) w
  · exact (c r hr).within (within_refl x) w
  · exact d j i u is

end ReplacedRooms

#print axioms ReplacedRooms.claimed_free

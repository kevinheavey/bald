import SpanRooms
import Straight
import IteratorStream
import SpanFront
import ReplacedExample

/-! The places that an object leaves, which its new sections take again. Each section gets aligned room inside of one place,
and no two get the same byte. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map bald_elf_replace_spans LinkAllocation LinkAllocation.Extracted
namespace OwnRooms

abbrev G := core.alloc.AllocatorCloneGlobal
abbrev Ord := Room.Insts.CoreCmpOrd

/-- The order of the set: by size, then by start. -/
def key (r : Room) : Nat := r.size.val * 2^64 + r.start.val

theorem key_same {a b : Room} (h : key a = key b) : a = b := by
  have := a.start.bv.isLt; have := b.start.bv.isLt
  have x : a.start.val < 2^64 := a.start.bv.isLt
  have y : b.start.val < 2^64 := b.start.bv.isLt
  unfold key at h
  have s : a.size.val = b.size.val := by omega
  have t : a.start.val = b.start.val := by omega
  cases a; cases b
  simp only [Room.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq s,UScalar.eq_of_val_eq t⟩

theorem compares : Compares Ord key := by
  intro a b
  have x : a.start.val < 2^64 := a.start.bv.isLt
  have y : b.start.val < 2^64 := b.start.bv.isLt
  show Room.Insts.CoreCmpOrd.cmp a b = _
  have order (u v : Std.U64) : lift (core.cmp.impls.OrdU64.cmp u v) = ok (compare u.val v.val) := by
    simp [core.cmp.impls.OrdU64.cmp,lift]
  have order' (u v : Std.U64) : core.cmp.impls.OrdU64.cmp u v = compare u.val v.val := by simp [core.cmp.impls.OrdU64.cmp]
  simp only [Room.Insts.CoreCmpOrd.cmp,order,order',bind_ok]
  rcases Nat.lt_trichotomy a.size.val b.size.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (show key a < key b by unfold key; omega)]
  · rw [Nat.compare_eq_eq.mpr h]
    rcases Nat.lt_trichotomy a.start.val b.start.val with g | g | g
    · rw [Nat.compare_eq_lt.mpr g,Nat.compare_eq_lt.mpr (show key a < key b by unfold key; omega)]
    · rw [Nat.compare_eq_eq.mpr g,Nat.compare_eq_eq.mpr (show key a = key b by unfold key; omega)]
    · rw [Nat.compare_eq_gt.mpr g,Nat.compare_eq_gt.mpr (show key b < key a by unfold key; omega)]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (show key b < key a by unfold key; omega)]

/-- Two places share no byte. -/
def Clear (a b : Room) : Prop := a.start.val + a.size.val ≤ b.start.val ∨ b.start.val + b.size.val ≤ a.start.val

def rooms (f : FreeRooms) : List Room := f.rooms.entries.map Prod.fst

/-- Free places in the set's order, with ends that are addresses, and apart. -/
structure Tidy (f : FreeRooms) : Prop where
  sorted : Ordered key f.rooms.entries
  fresh : f.rooms.allocated = false → f.rooms.entries = []
  ends : ∀ r ∈ rooms f, endAt r < Mir.bound
  apart : ∀ a ∈ rooms f, ∀ b ∈ rooms f, a ≠ b → Clear a b

theorem inserted {m : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) (r : Room) (few : m.entries.length < Std.Usize.max) :
    ∃ o m', BTreeMap.insert G Ord m r () = ok (o,m') ∧ Ordered key m'.entries ∧ m'.allocated = true ∧
      m'.entries.length ≤ m.entries.length + 1 ∧ ∀ x, x ∈ m'.entries.map Prod.fst ↔ x = r ∨ x ∈ m.entries.map Prod.fst := by
  obtain ⟨l,h,t,run,cut⟩ := split.spec (V := Unit) compares r sorted
  have length : m.entries.length = l.length + h.toList.length + t.length := by rw [cut.join]; simp; omega
  refine ⟨h.map Prod.snd,⟨l ++ ((h.map Prod.fst).getD r,()) :: t,true⟩,?_,cut.sorted sorted (),rfl,?_,?_⟩
  · simp only [BTreeMap.insert,run,bind_ok]
    show (if _ then _ else _) = _
    rw [ite_eq_left]
    simp only [List.length_append,List.length_cons]; omega
  · simp only [List.length_append,List.length_cons]; omega
  · have same : (h.map Prod.fst).getD r = r := by
      cases h with
      | none => rfl
      | some e => exact key_same (cut.equal e rfl)
    intro x
    rw [same,cut.join]
    cases h with
    | none => simp; tauto
    | some e =>
      have := key_same (cut.equal e rfl)
      simp [this]; tauto

theorem removed {m : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) (r : Room) :
    ∃ o m', BTreeMap.remove G (core.borrow.Borrow.Blanket Room) Ord Ord m r = ok (o,m') ∧ Ordered key m'.entries ∧
      m'.allocated = m.allocated ∧ m'.entries.length ≤ m.entries.length ∧ (r ∈ m.entries.map Prod.fst → m'.entries.length < m.entries.length) ∧
      ∀ x, x ∈ m'.entries.map Prod.fst ↔ x ≠ r ∧ x ∈ m.entries.map Prod.fst := by
  obtain ⟨l,h,t,run,cut⟩ := split.spec (V := Unit) compares r sorted
  have low : ∀ x ∈ l, x.1 ≠ r := fun x mem e => by have := cut.before x mem; rw [e] at this; omega
  have high : ∀ x ∈ t, x.1 ≠ r := fun x mem e => by have := cut.after x mem; rw [e] at this; omega
  have length : m.entries.length = l.length + h.toList.length + t.length := by rw [cut.join]; simp; omega
  refine ⟨h.map Prod.snd,⟨l ++ t,m.allocated⟩,by simp only [BTreeMap.remove,run,bind_ok]; rfl,?_,rfl,by simp; omega,?_,?_⟩
  · have := sorted
    rw [Ordered,cut.join] at this
    exact this.sublist (by cases h <;> simp)
  · intro mem
    cases h with
    | some e => simp at length ⊢; omega
    | none =>
      rw [cut.join] at mem
      simp only [Option.toList_none,List.append_nil,List.map_append,List.mem_append,List.mem_map] at mem
      rcases mem with ⟨x,a,b⟩ | ⟨x,a,b⟩
      · exact absurd b (low x a)
      · exact absurd b (high x a)
  · intro x
    rw [cut.join]
    simp only [List.map_append,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨e,a,rfl⟩ | ⟨e,a,rfl⟩)
      · exact ⟨low e a,.inl (.inl ⟨e,a,rfl⟩)⟩
      · exact ⟨high e a,.inr ⟨e,a,rfl⟩⟩
    · rintro ⟨ne,(⟨e,a,rfl⟩ | ⟨e,a,rfl⟩) | ⟨e,a,rfl⟩⟩
      · exact .inl ⟨e,a,rfl⟩
      · exact absurd (key_same (cut.equal e (by simpa using a))) ne
      · exact .inr ⟨e,a,rfl⟩

theorem set_insert {m m' : BTreeMap Room Unit alloc.alloc.Global} {r : Room} {o : Option Unit} (run : BTreeMap.insert G Ord m r () = ok (o,m')) :
    alloc.collections.btree.set.BTreeSet.insert G Ord m r = ok (o.isNone,m') := (Straight.pass run _).trans rfl

theorem set_remove {m m' : BTreeMap Room Unit alloc.alloc.Global} {r : Room} {o : Option Unit}
    (run : BTreeMap.remove G (core.borrow.Borrow.Blanket Room) Ord Ord m r = ok (o,m')) :
    alloc.collections.btree.set.BTreeSet.remove G (core.borrow.Borrow.Blanket Room) Ord Ord m r = ok (o.isSome,m') :=
  (Straight.pass run _).trans rfl

theorem set_next (l : List (Room × Unit)) :
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next ⟨l⟩ = ok (l.head?.map Prod.fst,⟨l.tail⟩) :=
  (Straight.pass (show Range.next ⟨l⟩ = _ from rfl) _).trans rfl

/-- **A place is given back.** It must be clear of the others. -/
theorem given {f : FreeRooms} (tidy : Tidy f) (r : Room) (clear : ∀ x ∈ rooms f, x ≠ r → Clear x r) (stop : endAt r < Mir.bound)
    (few : (rooms f).length < Std.Usize.max) :
    ∃ f', f.give r = ok f' ∧ Tidy f' ∧ (rooms f').length ≤ (rooms f).length + 1 ∧ ∀ x, x ∈ rooms f' ↔ x = r ∨ x ∈ rooms f := by
  obtain ⟨o,m,run,sorted,there,short,mem⟩ := inserted tidy.sorted r (by simpa [rooms] using few)
  have good : ∀ miss, Tidy ⟨m,miss⟩ := by
    intro miss
    refine ⟨sorted,fun h => by simp [there] at h,?_,?_⟩
    · intro x hx
      rcases (mem x).mp hx with rfl | h
      · exact stop
      · exact tidy.ends x h
    · intro a ha b hb ne
      rcases (mem a).mp ha with rfl | h <;> rcases (mem b).mp hb with rfl | h'
      · exact absurd rfl ne
      · exact (clear b h' (Ne.symm ne)).symm
      · exact clear a h ne
      · exact tidy.apart a h b h' ne
  have asked : ∃ b, core.option.Option.is_some_and
      FreeRooms.give.closure.Insts.CoreOpsFunctionFnOnceTuplePairU64NonZeroU64NonZeroU64InnerBool f.last_miss r.size = ok b := by
    cases f.last_miss with
    | none => exact ⟨_,rfl⟩
    | some e => exact ⟨_,rfl⟩
  obtain ⟨b,asked⟩ := asked
  have run := set_insert run
  cases b with
  | true =>
    exact ⟨⟨m,none⟩,by simp only [FreeRooms.give,run,bind_ok]; exact (Straight.pass asked _).trans rfl,good _,by simpa [rooms] using short,mem⟩
  | false =>
    exact ⟨⟨m,f.last_miss⟩,by simp only [FreeRooms.give,run,bind_ok]; exact (Straight.pass asked _).trans rfl,good _,by simpa [rooms] using short,mem⟩

/-- A search answers for one of the items, if it answers at all. -/
theorem searched {I T B P : Type} (it : core.iter.traits.iterator.Iterator I T) (f : core.ops.function.FnMut P T (Option B)) (p : P)
    (Q : T → B → Prop) {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs)
    (does : ∀ x ∈ xs, ∃ y, f.call_mut p x = ok (y,p) ∧ ∀ b, y = some b → Q x b) :
    ∃ o j, core.iter.traits.iterator.Iterator.find_map.default it f i p = ok (o,j) ∧ ∀ b, o = some b → ∃ x ∈ xs, Q x b := by
  induction read with
  | @nil i j stop =>
    refine ⟨none,j,?_,by simp⟩
    unfold core.iter.traits.iterator.Iterator.find_map.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    obtain ⟨y,run,good⟩ := does x (by simp)
    cases y with
    | some b =>
      refine ⟨some b,j,?_,?_⟩
      · unfold core.iter.traits.iterator.Iterator.find_map.default
        rw [loop.eq_def]
        simp [step,run]
      · intro b' h; exact ⟨x,by simp,good _ h⟩
    | none =>
      obtain ⟨o,k,run',good'⟩ := ih fun x mem => does x (by simp [mem])
      refine ⟨o,k,?_,fun b h => let ⟨x,m,q⟩ := good' b h; ⟨x,by simp [m],q⟩⟩
      rw [← run']
      unfold core.iter.traits.iterator.Iterator.find_map.default
      conv_lhs => rw [loop.eq_def]
      simp [step,run]

/-- The set's iterator gives its entries, and `take` the first of them. -/
theorem first_few (l : List (Room × Unit)) : ∀ (n : Std.Usize),
    IteratorStream.Reads (core.iter.traits.iterator.IteratorTake
      (alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT Room)).next ⟨⟨l⟩,n⟩ ((l.map Prod.fst).take n.val) := by
  induction l with
  | nil =>
    intro n
    rw [List.map_nil,List.take_nil]
    by_cases z : n.val = 0
    · refine .nil (j := (⟨⟨[]⟩,n⟩ : core.iter.adapters.take.Take (alloc.collections.btree.set.Range Room))) ?_
      show core.iter.adapters.take.IteratorTake.next _ _ = _
      simp [core.iter.adapters.take.IteratorTake.next,z]
    · obtain ⟨m,h,_⟩ := Straight.minusSize n 1#usize (by simp; omega)
      refine .nil (j := (⟨⟨[]⟩,m⟩ : core.iter.adapters.take.Take (alloc.collections.btree.set.Range Room))) ?_
      show core.iter.adapters.take.IteratorTake.next _ _ = _
      simp only [core.iter.adapters.take.IteratorTake.next,ite_eq_right z,h,bind_ok]
      exact (Straight.pass (set_next []) _).trans rfl
  | cons e l ih =>
    intro n
    by_cases z : n.val = 0
    · rw [z]
      refine .nil (j := (⟨⟨e :: l⟩,n⟩ : core.iter.adapters.take.Take (alloc.collections.btree.set.Range Room))) ?_
      show core.iter.adapters.take.IteratorTake.next _ _ = _
      simp [core.iter.adapters.take.IteratorTake.next,z]
    · obtain ⟨m,h,_,val⟩ := Straight.minusSize n 1#usize (by simp; omega)
      rw [show n.val = m.val + 1 by simp at val; omega,List.map_cons,List.take_succ_cons]
      refine .cons (j := (⟨⟨l⟩,m⟩ : core.iter.adapters.take.Take (alloc.collections.btree.set.Range Room))) ?_ (ih m)
      show core.iter.adapters.take.IteratorTake.next _ _ = _
      simp only [core.iter.adapters.take.IteratorTake.next,ite_eq_right z,h,bind_ok]
      exact (Straight.pass (set_next (e :: l)) _).trans rfl

/-- `n` bytes from `p` are inside of `r` at the alignment, and `tail` is what follows them in `r`. -/
structure Cuts (r : Room) (n : Std.U64) (a : Alignment) (p : Std.U64) (tail : Room) : Prop where
  low : r.start.val ≤ p.val
  aligned : a.inner.val.val ∣ p.val
  next : tail.start.val = p.val + n.val
  stop : tail.start.val + tail.size.val = r.start.val + r.size.val

theorem placed (r : Room) (n : Std.U64) (a : Alignment) (ends : endAt r < Mir.bound) :
    ∃ o, r.place n a = ok o ∧ ∀ p tail, o = some (p,tail) → Cuts r n a p tail := by
  obtain ⟨o,run,good⟩ := returns (roomPlacement r n a ends)
  refine ⟨o,run,?_⟩
  rintro p tail rfl
  obtain ⟨⟨low,dvd,_⟩,next,stop⟩ := good
  have pos : 1 ≤ a.inner.val.val := by have := a.inner.property; omega
  refine ⟨low,?_,next,stop⟩
  simp only [Mir.Request.a,max_eq_left pos] at dvd
  exact Nat.dvd_of_mod_eq_zero dvd

/-- **A section takes room from one place.** Its bytes are inside of that place, at its alignment. What is left is apart from
them: other places, and the end of this one. Without an answer nothing changes. -/
theorem taken {f : FreeRooms} (tidy : Tidy f) (n : Std.U64) (a : Alignment) (few : (rooms f).length ≤ Std.Usize.max) :
    ∃ o f', f.take n a = ok (o,f') ∧ Tidy f' ∧ (rooms f').length ≤ (rooms f).length ∧
      match o with
      | none => rooms f' = rooms f
      | some p => ∃ r ∈ rooms f, r.start.val ≤ p.val ∧ p.val + n.val ≤ r.start.val + r.size.val ∧ a.inner.val.val ∣ p.val ∧
          ∀ x ∈ rooms f', (x ∈ rooms f ∧ x ≠ r) ∨ (p.val + n.val ≤ x.start.val ∧ x.start.val + x.size.val = r.start.val + r.size.val) := by
  have asked : ∃ b, core.option.PartialEqOption.eq (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU64
      (core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero core.num.nonzero.ZeroablePrimitiveU64 core.cmp.PartialEqU64))
      f.last_miss (some (n,a)) = ok b := by
    cases f.last_miss with
    | none => exact ⟨_,rfl⟩
    | some e =>
      obtain ⟨u,v⟩ := e
      obtain ⟨c,first⟩ : ∃ c, core.cmp.PartialEqU64.eq u n = ok c := ⟨_,rfl⟩
      obtain ⟨d,second⟩ : ∃ d, core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq core.num.nonzero.ZeroablePrimitiveU64
          core.cmp.PartialEqU64 v a = ok d := ⟨_,rfl⟩
      simp only [core.option.PartialEqOption.eq,core.tuple.PartialEqPair.eq]
      cases c with
      | true => exact ⟨d,(Straight.pass first _).trans second⟩
      | false => exact ⟨false,(Straight.pass first _).trans rfl⟩
  obtain ⟨b,asked⟩ := asked
  -- Taking one place out, and putting what is left of it back.
  have cut (r : Room) (mem : r ∈ rooms f) (p : Std.U64) (tail : Room) (good : Cuts r n a p tail)
      (m : BTreeMap Room Unit alloc.alloc.Global) (sorted : Ordered key m.entries) (alloc_ : m.allocated = f.rooms.allocated)
      (short : m.entries.length < f.rooms.entries.length)
      (is : ∀ x, x ∈ m.entries.map Prod.fst ↔ x ≠ r ∧ x ∈ rooms f) :
      ∃ f', (if tail.size ≥ 16#u64 then do
          let (_,s) ← alloc.collections.btree.set.BTreeSet.insert G Ord m tail
          ok (some p,(⟨s,none⟩ : FreeRooms))
        else ok (some p,⟨m,none⟩)) = ok (some p,f') ∧ Tidy f' ∧ (rooms f').length ≤ (rooms f).length ∧
        ∀ x ∈ rooms f', (x ∈ rooms f ∧ x ≠ r) ∨ (p.val + n.val ≤ x.start.val ∧ x.start.val + x.size.val = r.start.val + r.size.val) := by
    have base : Tidy ⟨m,none⟩ := ⟨sorted,fun h => by
        have := tidy.fresh (alloc_ ▸ h)
        rw [this] at short; simp at short,
      fun x hx => tidy.ends x ((is x).mp hx).2,fun x hx y hy => tidy.apart x ((is x).mp hx).2 y ((is y).mp hy).2⟩
    split
    · have within : endAt tail = endAt r := good.stop
      obtain ⟨o,m',run,sorted',there,short',mem'⟩ := inserted sorted tail (by simp only [rooms,List.length_map] at few; omega)
      refine ⟨⟨m',none⟩,(Straight.pass (set_insert run) _).trans rfl,⟨sorted',fun h => by simp [there] at h,?_,?_⟩,?_,?_⟩
      · intro x hx
        rcases (mem' x).mp hx with rfl | h
        · rw [within]; exact tidy.ends r mem
        · exact base.ends x h
      · have out : ∀ x ∈ m.entries.map Prod.fst, Clear x tail := by
          intro x hx
          obtain ⟨ne,old⟩ := (is x).mp hx
          have := tidy.apart x old r mem ne
          have := good.low; have := good.next; have := good.stop
          unfold Clear at *; omega
        intro x hx y hy ne
        rcases (mem' x).mp hx with rfl | h <;> rcases (mem' y).mp hy with rfl | h'
        · exact absurd rfl ne
        · exact (out y h').symm
        · exact out x h
        · exact base.apart x h y h' ne
      · simp only [rooms,List.length_map]; omega
      · intro x hx
        rcases (mem' x).mp hx with rfl | h
        · exact .inr ⟨by rw [good.next],good.stop⟩
        · exact .inl ⟨((is x).mp h).2,((is x).mp h).1⟩
    · exact ⟨_,rfl,base,by simp only [rooms,List.length_map]; omega,fun x hx => .inl ⟨((is x).mp hx).2,((is x).mp hx).1⟩⟩
  unfold FreeRooms.take
  simp only [asked,bind_ok]
  cases b with
  | true => exact ⟨none,f,rfl,tidy,Nat.le_refl _,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,alloc.collections.btree.set.BTreeSet.first,bind_ok]
    cases entries : f.rooms.entries with
    | nil =>
      refine ⟨none,f,?_,tidy,Nat.le_refl _,rfl⟩
      simp only [List.head?_nil,Option.map_none,core.option.Try.branch,bind_ok]
      exact Straight.pass (x := none) rfl _
    | cons e rest =>
      have mem : e.1 ∈ rooms f := by simp [rooms,entries]
      obtain ⟨o,run,good⟩ := placed e.1 n a (tidy.ends _ mem)
      simp only [List.head?_cons,Option.map_some,core.option.Try.branch,bind_ok,run]
      cases o with
      | some t =>
        obtain ⟨p,tail⟩ := t
        have sorted := tidy.sorted
        rw [Ordered,entries,List.pairwise_cons] at sorted
        obtain ⟨f',run',tidy',short,rest'⟩ := cut e.1 mem p tail (good p tail rfl) ⟨rest,f.rooms.allocated⟩ sorted.2 rfl
          (by simp [entries]) (by
            intro x
            have away : ∀ y ∈ rest, y.1 ≠ e.1 := fun y hy h => by have := sorted.1 y hy; rw [h] at this; omega
            simp only [rooms,entries,List.map_cons,List.mem_cons]
            constructor
            · intro h
              obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
              exact ⟨away y hy,.inr h⟩
            · rintro ⟨ne,rfl | h⟩
              · exact absurd rfl ne
              · exact h)
        refine ⟨some p,f',?_,tidy',short,e.1,mem,(good p tail rfl).low,?_,(good p tail rfl).aligned,rest'⟩
        · rw [← run']
          simp only [alloc.collections.btree.set.BTreeSet.pop_first,entries,List.tail_cons,bind_ok]
          rfl
        · have := (good p tail rfl).next; have := (good p tail rfl).stop; omega
      | none =>
        let from_ : Room := ⟨n,0#u64⟩
        obtain ⟨big,listed,range⟩ : ∃ big : List (Room × Unit), (∀ x ∈ big, x ∈ f.rooms.entries) ∧
            BTreeMap.range G Ord (core.borrow.Borrow.Blanket Room) Ord (core.ops.range.BoundsRangeFrom Room) f.rooms ⟨from_⟩ = ok ⟨big⟩ := by
          have kept : ∀ l : List (Room × Unit), ∃ big, between (core.borrow.Borrow.Blanket Room) Ord (.Included from_) .Unbounded l = ok big ∧ ∀ x ∈ big, x ∈ l := by
            intro l
            induction l with
            | nil => exact ⟨[],rfl,by simp⟩
            | cons y l ih =>
              obtain ⟨big,run,sub⟩ := ih
              have above_ : above Ord (.Included from_) y.1 = ok (compare (key y.1) (key from_) != .lt) := 
                (Straight.pass (compares y.1 from_) _).trans rfl
              simp only [between,core.borrow.Borrow.Blanket.borrow,bind_ok,above_,below,run,ite_true]
              split
              · exact ⟨_,rfl,fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> simp_all⟩
              · exact ⟨_,rfl,fun x hx => List.mem_cons_of_mem _ (sub x hx)⟩
          obtain ⟨big,run,sub⟩ := kept f.rooms.entries
          have there : f.rooms.allocated = true := by
            cases h : f.rooms.allocated with
            | true => rfl
            | false => have := tidy.fresh h; simp [entries] at this
          exact ⟨big,sub,by simp [BTreeMap.range,there,core.ops.range.BoundsRangeFrom.start_bound,core.ops.range.BoundsRangeFrom.end_bound,validate,run]⟩
        obtain ⟨o,j,found,sound⟩ := searched (core.iter.traits.iterator.IteratorTake
            (alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT Room))
          FreeRooms.take.closure.Insts.CoreOpsFunctionFnMutTupleShared1RoomOptionPairRoomPairU64Room (n,a)
          (fun r b => b.1 = r ∧ Cuts r n a b.2.1 b.2.2) (first_few big 64#usize) (by
            intro r hr
            have : r ∈ rooms f := by
              obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
              exact List.mem_map_of_mem (listed y hy)
            obtain ⟨o,run,good⟩ := placed r n a (tidy.ends r this)
            cases o with
            | none =>
              refine ⟨none,?_,by simp⟩
              exact (Straight.pass run _).trans (Straight.pass (x := none) rfl _)
            | some t =>
              refine ⟨some (r,t),?_,fun b h => by cases h; exact ⟨rfl,good t.1 t.2 rfl⟩⟩
              exact (Straight.pass run _).trans ((Straight.pass (x := some (r,t)) (by
                show core.option.Option.map _ (some t) r = _
                exact (Straight.pass (x := (r,t)) rfl _).trans rfl) _).trans rfl))
        have listed_ : alloc.collections.btree.set.BTreeSet.range G Ord (core.borrow.Borrow.Blanket Room) Ord (core.ops.range.BoundsRangeFrom Room)
            f.rooms ⟨from_⟩ = ok ⟨big⟩ := range
        rw [listed_,bind_ok]
        simp only [core.iter.traits.iterator.Iterator.take.trait_default,core.iter.traits.iterator.Iterator.take.default,bind_ok]
        simp only [found,bind_ok]
        cases o with
        | none => exact ⟨none,⟨f.rooms,some (n,a)⟩,rfl,⟨tidy.sorted,tidy.fresh,tidy.ends,tidy.apart⟩,Nat.le_refl _,rfl⟩
        | some b =>
          obtain ⟨r,p,tail⟩ := b
          obtain ⟨x,hx,eq,good⟩ := sound _ rfl
          simp only at eq good
          subst eq
          have mem : r ∈ rooms f := by
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
            exact List.mem_map_of_mem (listed y hy)
          obtain ⟨o,m,run,sorted,alloc_,_,short,is⟩ := removed tidy.sorted r
          obtain ⟨f',run',tidy',short',rest'⟩ := cut r mem p tail good m sorted alloc_ (short mem) is
          refine ⟨some p,f',?_,tidy',short',r,mem,good.low,?_,good.aligned,rest'⟩
          · rw [← run']
            exact Straight.pass (set_remove run) _
          · have := good.next; have := good.stop; omega

/-! ## The claims that the join of the places reads (`ReplacedRooms`) -/

def span (r : Room) : ReplacedRooms.Span := ⟨r.start.val,r.start.val + r.size.val⟩

theorem Tidy.spans {f : FreeRooms} (tidy : Tidy f) : ((rooms f).map span).Pairwise ReplacedRooms.Apart := by
  have distinct : (rooms f).Pairwise (· ≠ ·) := by
    unfold rooms
    rw [List.pairwise_map]
    exact tidy.sorted.imp fun lt eq => by rw [eq] at lt; omega
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun a b ne => tidy.apart _ a _ b ne) distinct

/-- A section that takes an old place of its object makes the claim `again`. -/
theorem again_claims {f : FreeRooms} (tidy : Tidy f) (n : Std.U64) (a : Alignment) (few : (rooms f).length ≤ Std.Usize.max)
    {p : Std.U64} {f' : FreeRooms} (ran : f.take n a = ok (some p,f')) (l : ReplacedRooms.Land) (s : ReplacedRooms.State)
    (is : s.free = (rooms f).map span) :
    ReplacedRooms.Claims l s ⟨p.val,p.val + n.val⟩
      { s with claimed := ⟨p.val,p.val + n.val⟩ :: s.claimed, free := (rooms f').map span } := by
  obtain ⟨o,g,run,tidy',_,post⟩ := taken tidy n a few
  obtain ⟨rfl,rfl⟩ : o = some p ∧ g = f' := by rw [run] at ran; simpa using ran
  obtain ⟨r,mem,low,high,_,cut⟩ := post
  refine .again s _ (span r) _ (by rw [is]; exact List.mem_map_of_mem mem) ⟨low,high⟩ ?_ tidy'.spans
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rcases cut y hy with ⟨old,ne⟩ | ⟨after,stop⟩
  · exact .inl ⟨by rw [is]; exact List.mem_map_of_mem old,tidy.apart y old r mem ne⟩
  · exact .inr ⟨⟨by simp only [span]; omega,by simp only [span]; omega⟩,after⟩

/-- A section that goes to the unused end of a segment makes the claim `fresh`, at its alignment. -/
theorem fresh_claims (c : cursor.Cursor) (n a : Std.U64) (valid : c.next ≤ c.end) {p : Std.U64} {c' : cursor.Cursor}
    (ran : c.take n a = ok (.Ok p,c')) (l : ReplacedRooms.Land) (s : ReplacedRooms.State) (before after : List ReplacedRooms.Span)
    (is : s.unused = before ++ ⟨c.next.val,c.end.val⟩ :: after) :
    max a.val 1 ∣ p.val ∧ ReplacedRooms.Claims l s ⟨p.val,p.val + n.val⟩
      { s with claimed := ⟨p.val,p.val + n.val⟩ :: s.claimed, unused := before ++ ⟨c'.next.val,c'.end.val⟩ :: after } ∧
      c'.next ≤ c'.end ∧ ReplacedRooms.Within ⟨p.val,p.val + n.val⟩ ⟨c.next.val,c.end.val⟩ := by
  obtain ⟨⟨o,d⟩,run,post⟩ := returns (appendExact c n a valid)
  obtain ⟨rfl,rfl⟩ : o = .Ok p ∧ d = c' := by rw [run] at ran; simpa using ran
  obtain ⟨⟨low,dvd,_⟩,next,within,stop⟩ := post
  have within : d.next.val ≤ d.end.val := within
  have stop : d.end.val = c.end.val := congrArg UScalar.val stop
  simp only at next low dvd
  refine ⟨Nat.dvd_of_mod_eq_zero (by simpa [Mir.Request.a,Nat.max_comm] using dvd),?_,within,low,by simp only; omega⟩
  rw [next,stop]
  exact .fresh s _ before after ⟨c.next.val,c.end.val⟩ _ is ⟨low,by simp only; omega⟩ ⟨by simp only; omega,Nat.le_refl _⟩
    (.inr (Nat.le_refl _))

#print axioms given
#print axioms taken
#print axioms again_claims
#print axioms fresh_claims

end OwnRooms

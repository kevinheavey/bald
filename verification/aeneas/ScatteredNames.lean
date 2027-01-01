import ResolveNames
import LoopRounds
import Straight

/-! Bald sorts the global names of a file by shard. Each shard gets a range of places, and has its names there in the order
of the file. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_names
variable {R T : Type}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem got {n : Std.Usize} {a : Std.Array Std.U32 n} {i : Std.Usize} {x} (h : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · cases show False by simp at h
  · rename_i y there
    rw [← equal h]; exact there

private theorem set_ {n : Std.Usize} {a b : Std.Array Std.U32 n} {i : Std.Usize} {x} (h : Array.update a i x = ok b) :
    i.val < a.val.length ∧ b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · cases show False by simp at h
  · rename_i y there
    have there : a.val[i.val]? = some y := there
    rw [← equal h]; exact ⟨(List.getElem?_eq_some_iff.mp there).1,by simp⟩

private theorem plus {a b c : Std.U32} (h : a + b = ok c) (few : a.val + b.val < 2^32) : c.val = a.val + b.val := by
  obtain ⟨z,run,is⟩ := Straight.plus32 a b (by scalar_tac)
  rw [equal (h.symm.trans run)]; exact is.2

private theorem wrapped {a b c : Std.U32} (h : (lift (Std.U32.wrapping_add a b) : Result Std.U32) = ok c) (few : a.val + b.val < 2^32) : c.val = a.val + b.val := by
  obtain ⟨z,_,wrap,is⟩ := Straight.plus32 a b (by scalar_tac)
  rw [← equal h,wrap]; exact is

-- The code differs between the modes with and without overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
macro "total" h:term:max few:term:max : term => `(by first | exact plus $h $few | exact wrapped $h $few)

/-- How many of the first `k` names are in shard `s`. `l` has the shard of each name. -/
def before (l : List Nat) (s k : Nat) : Nat := ((l.take k).filter (· == s)).length
/-- How many names are in the shards before `s`. -/
def base (l : List Nat) (s : Nat) : Nat := (l.filter (· < s)).length

private theorem before_next {l : List Nat} {s k t : Nat} (here : l[k]? = some t) : before l s (k+1) = before l s k + if t = s then 1 else 0 := by
  obtain ⟨lt,val⟩ := List.getElem?_eq_some_iff.mp here
  rw [before,List.take_succ_eq_append_getElem lt,val,List.filter_append,List.length_append,← before]
  by_cases e : t = s <;> simp [e]

private theorem before_le (l : List Nat) (s k : Nat) : before l s k ≤ before l s l.length := by
  unfold before
  rw [List.take_length]
  exact ((List.take_sublist k l).filter _).length_le

private theorem before_all (l : List Nat) (s : Nat) : before l s l.length ≤ l.length := by
  rw [before,List.take_length]; exact List.length_filter_le ..

theorem base_next (l : List Nat) (s : Nat) : base l (s+1) = base l s + before l s l.length := by
  rw [before,List.take_length]
  unfold base
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem base_le (l : List Nat) (s : Nat) : base l s ≤ l.length := List.length_filter_le ..

/-- The names of a file: `l` has their shards, `entry` what the shards get, and `slot` what the slots of the names get.
`Good` is what else the reader promises of a name. -/
structure Scattered (inst : scatter.Rows R T) (l : List Nat) (entry : Nat → T) (slot : Nat → Std.U32) (Good : Nat → Prop) (Inv : R → Prop) : Prop where
  counted : ∀ {r i s r'}, Inv r → inst.counted r i = ok (s,r') → l[i.val]? = some s.val ∧ Inv r'
  next : ∀ {r i w r'}, Inv r → inst.next r i = ok (w,r') → l[i.val]? = some w.shard.val ∧ w.entry = entry i.val ∧ w.slot = slot i.val ∧ Good i.val ∧ Inv r'

variable {inst : scatter.Rows R T} {l : List Nat} {entry : Nat → T} {slot : Nat → Std.U32} {Good : Nat → Prop} {Inv : R → Prop}

private theorem counting (rows : Scattered inst l entry slot Good Inv) (few : l.length < 2^32) (n : Nat) : ∀ {a b : Std.Usize} {r r' : R} {c c' : Std.Array Std.U32 16#usize},
    b.val - a.val = n → a.val ≤ b.val → Inv r → (∀ s < 16, ∃ x, c.val[s]? = some x ∧ x.val = before l s a.val) →
    scatter.count_shards_loop inst ⟨a,b⟩ r c = ok (c',r') → Inv r' ∧ ∀ s < 16, ∃ x, c'.val[s]? = some x ∧ x.val = before l s b.val := by
  induction n with
  | zero =>
    intro a b r r' c c' left le keeps inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [scatter.count_shards_loop,LoopRounds.last (y := (c,r)) (by simp [scatter.count_shards_loop.body,done_])] at ran
    cases equal ran
    rw [show b.val = a.val by omega]; exact ⟨keeps,inv⟩
  | succ n ih =>
    intro a b r r' c c' left le keeps inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [scatter.count_shards_loop,loop.eq_1] at ran
    simp only [scatter.count_shards_loop.body,step,bind_ok] at ran
    obtain ⟨x,body,ran⟩ := unbind ran
    obtain ⟨⟨s,r1⟩,one,body⟩ := unbind body
    obtain ⟨y,read,body⟩ := unbind body
    obtain ⟨z,more,body⟩ := unbind body
    obtain ⟨c1,wrote,body⟩ := unbind body
    rw [← equal body] at ran
    obtain ⟨here,keeps⟩ := rows.counted keeps one
    obtain ⟨inside,eq⟩ := set_ wrote
    exact ih (by omega) (by omega) keeps (fun t lt => by
      obtain ⟨x,old,is⟩ := inv t lt
      rw [eq,val,before_next here]
      by_cases e : s.val = t
      · subst e
        rw [got read] at old; cases old
        have one := before_next (s := s.val) here
        simp only [ite_true] at one
        have := before_le l s.val (a.val+1)
        have := before_all l s.val
        exact ⟨z,List.getElem?_set_self inside,by rw [show z.val = y.val + (1#u32 : Std.U32).val from total more (by rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega),is]; simp⟩
      · exact ⟨x,by simp [e,old],by simp [e,is]⟩) ran

/-- The bit of a shard. -/
theorem mark {s : Std.Usize} {x : Std.U16} (small : s.val < 16)
    (h : (1#u16 <<< s : Result Std.U16) = ok x ∨ (lift (Std.U16.wrapping_shl 1#u16 (UScalar.cast .U32 s)) : Result Std.U16) = ok x) (t : Nat) :
    x.val.testBit t = true ↔ t = s.val := by
  have is : x.val = 2^s.val := by
    rcases h with h | h
    · obtain ⟨y,run,val,_⟩ := Straight.result (U16.ShiftLeft_spec 1#u16 s (by simpa using small))
      rw [equal (h.symm.trans run),val]
      have : (1#u16 : Std.U16).val = 1 := rfl
      rw [this,Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) small) (by simp [U16.size,U16.numBits]))
    · rw [← equal h]
      have cast : (UScalar.cast .U32 s : Std.U32).val = s.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
      change (1#16 <<< ((UScalar.cast .U32 s : Std.U32).val % 16)).toNat = _
      rw [cast,Nat.mod_eq_of_lt small]
      generalize s.val = k at small
      interval_cases k <;> rfl
  rw [is,Nat.testBit_two_pow]
  exact decide_eq_true_iff.trans eq_comm

/-- Each file has one interval in each shard, possibly separated by other files' entries.
Its end must still fit in the u32 cursor. -/
structure Intervals (l : List Nat) (origin : Nat → Nat) : Prop where
  fits : ∀ s < 16, origin s + before l s l.length < 2^32
  ordered : ∀ {s t}, s < t → t < 16 → origin s + before l s l.length ≤ origin t

theorem Intervals.adjacent {l : List Nat} (few : l.length < 2^32) : Intervals l (base l) where
  fits s _ := by rw [← base_next]; exact Nat.lt_of_le_of_lt (base_le l _) few
  ordered {u v} h _ := by
    rw [← base_next]
    unfold base
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    exact List.countP_mono_left fun x _ h' => by simp at h' ⊢; omega

/-- Two names never get one place. -/
private theorem apart {origin : Nat → Nat} (ranges : Intervals l origin) (small : ∀ s ∈ l, s < 16)
    {i j s t : Nat} (hi : l[i]? = some s) (hj : l[j]? = some t) (lt : i < j) :
    origin s + before l s i ≠ origin t + before l t j := by
  have grow (u : Nat) : before l u (i+1) ≤ before l u j := by
    unfold before
    exact (((List.take_sublist_take_left (by omega : i+1 ≤ j)).filter _)).length_le
  have one := before_next (s := s) hi
  have two := before_next (s := t) hj
  have := before_le l s (i+1)
  have := before_le l t (j+1)
  simp only [ite_true] at one two
  rcases Nat.lt_trichotomy s t with h | h | h
  · have := ranges.ordered h (small _ (List.mem_of_getElem? hj)); omega
  · subst h; have := grow s; omega
  · have := ranges.ordered h (small _ (List.mem_of_getElem? hi)); omega

/-- What the loop has written for the first `k` names. -/
private structure Written (l : List Nat) (origin : Nat → Nat) (initial : List T) (entry : Nat → T) (slot : Nat → Std.U32) (Good : Nat → Prop) (old : List Std.U32) (k : Nat) (target : List T) (slots : List Std.U32) (empty : Nat) : Prop where
  sorted : ∀ i < k, ∀ s, l[i]? = some s → target[origin s + before l s i]? = some (entry i)
  slots : ∀ i, slots[i]? = if i < k ∧ slot i ≠ 0#u32 then some (slot i) else old[i]?
  empty : ∀ s, empty.testBit s = true ↔ ∃ i < k, l[i]? = some s ∧ slot i = 0#u32
  good : ∀ i < k, Good i
  outside : ∀ j, (∀ s < 16, j < origin s ∨ origin s + before l s l.length ≤ j) → target[j]? = initial[j]?

private theorem written {T : Type} {s t : Slice T} {i : Std.Usize} {x : T} (h : Slice.update s i x = ok t) : i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · cases show False by simp at h
  · rename_i y there
    have there : s.val[i.val]? = some y := there
    rw [← equal h]; exact ⟨(List.getElem?_eq_some_iff.mp there).1,by simp⟩

private theorem placing {origin : Nat → Nat} (ranges : Intervals l origin) {initial : List T} (rows : Scattered inst l entry slot Good Inv) (small : ∀ s ∈ l, s < 16) {old : List Std.U32} (n : Nat) :
    ∀ {a b : Std.Usize} {r : R} {out} {c : Std.Array Std.U32 17#usize} {sorted : Slice T} {slots : Slice Std.U32} {empty : Std.U16}, b.val - a.val = n → a.val ≤ b.val → Inv r →
    (∀ s < 16, ∃ x, c.val[s]? = some x ∧ x.val = origin s + before l s a.val) → Written l origin initial entry slot Good old a.val sorted.val slots.val empty.val →
    scatter.scatter_loop inst ⟨a,b⟩ r sorted slots c empty = ok out → Inv out.2.1 ∧ Written l origin initial entry slot Good old b.val out.2.2.1.val out.2.2.2.val out.1.val := by
  induction n with
  | zero =>
    intro a b r out c sorted slots empty left le keeps _ inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [scatter.scatter_loop,LoopRounds.last (y := (empty,r,sorted,slots)) (by simp [scatter.scatter_loop.body,done_])] at ran
    cases equal ran
    rw [show b.val = a.val by omega]; exact ⟨keeps,inv⟩
  | succ n ih =>
    intro a b r out c sorted slots empty left le keeps cursor inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [scatter.scatter_loop,loop.eq_1] at ran
    simp only [scatter.scatter_loop.body,step,bind_ok] at ran
    obtain ⟨x,body,ran⟩ := unbind ran
    obtain ⟨⟨w,r1⟩,one,body⟩ := unbind body
    obtain ⟨y,read,body⟩ := unbind body
    obtain ⟨z,more,body⟩ := unbind body
    obtain ⟨c1,wrote,body⟩ := unbind body
    obtain ⟨⟨slots1,empty1⟩,filled,body⟩ := unbind body
    obtain ⟨p,wide,body⟩ := unbind body
    obtain ⟨⟨t,back⟩,taken,body⟩ := unbind body
    obtain ⟨sorted1,put,body⟩ := unbind body
    rw [← equal body] at ran
    have wide := equal wide
    obtain ⟨here,entry_,slot_,good_,keeps⟩ := rows.next keeps one
    have lt := small _ (List.mem_of_getElem? here)
    obtain ⟨inside,eq⟩ := set_ wrote
    obtain ⟨y',old_,is⟩ := cursor w.shard.val lt
    rw [got read] at old_; cases old_
    have := ranges.fits _ lt
    have one_ := before_next (s := w.shard.val) here
    simp only [ite_true] at one_
    have := before_le l w.shard.val (a.val+1)
    have place_ : p.val = origin w.shard.val + before l w.shard.val a.val := by
      rw [← is,← wide,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.hBounds (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]))
    have same_ : (back t).val = sorted.val := by
      unfold Slice.index_mut_usize at taken
      obtain ⟨t',read',taken⟩ := unbind taken
      cases equal taken
      have at_ : sorted.val[p.val]? = some t := by
        unfold Slice.index_usize at read'
        split at read'
        · cases show False by simp at read'
        · rename_i x there; rw [← equal read']; exact there
      obtain ⟨room,is⟩ := List.getElem?_eq_some_iff.mp at_
      rw [← is]; simp
    obtain ⟨room,sets⟩ := written put
    rw [same_] at room sets
    refine ih (by omega) (by omega) keeps (fun t small_ => ?_) ⟨fun i below t at_i => ?_,fun i => ?_,fun t => ?_,fun i below => if e : i = a.val then e ▸ good_ else inv.good i (by omega),fun j other => ?_⟩ ran
    · obtain ⟨x,old,isx⟩ := cursor t small_
      rw [eq,val,before_next here]
      by_cases e : w.shard.val = t
      · subst e
        exact ⟨z,List.getElem?_set_self inside,by rw [show z.val = y.val + (1#u32 : Std.U32).val from total more (by rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega),is]; simp; omega⟩
      · exact ⟨x,by simp [e,old],by simp [e,isx]⟩
    · rw [sets]
      by_cases e : i = a.val
      · subst e
        rw [here] at at_i; cases at_i
        rw [← place_,List.getElem?_set_self room,entry_]
      · have := apart ranges small at_i here (by omega)
        rw [List.getElem?_set_ne (by omega)]; exact inv.sorted i (by omega) t at_i
    · split at filled
      · rename_i none_
        have none_ : slot a.val = 0#u32 := slot_ ▸ none_
        obtain ⟨_,_,filled⟩ := unbind filled
        obtain ⟨_,_,filled⟩ := unbind filled
        cases equal filled
        rw [inv.slots i]
        by_cases e : i = a.val
        · subst e; rw [ite_eq_right (by simp [none_]),ite_eq_right (by simp [none_])]
        · exact if_congr (by constructor <;> (rintro ⟨x,y⟩; exact ⟨by omega,y⟩)) rfl rfl
      · rename_i some_
        obtain ⟨_,put',filled⟩ := unbind filled
        cases equal filled
        obtain ⟨room',sets'⟩ := written put'
        rw [sets']
        by_cases e : i = a.val
        · subst e
          rw [List.getElem?_set_self room',ite_eq_left ⟨by omega,slot_ ▸ some_⟩,slot_]
        · rw [List.getElem?_set_ne (by omega),inv.slots i]
          exact if_congr (by constructor <;> (rintro ⟨x,y⟩; exact ⟨by omega,y⟩)) rfl rfl
    · split at filled
      · rename_i none_
        have none_ : slot a.val = 0#u32 := slot_ ▸ none_
        obtain ⟨bit,shift,filled⟩ := unbind filled
        obtain ⟨_,join,filled⟩ := unbind filled
        cases equal join
        cases equal filled
        have bit_ := mark lt (by first | exact .inl shift | exact .inr shift) t
        have or_ : (empty ||| bit).val = empty.val ||| bit.val := by simp
        rw [or_,Nat.testBit_or,Bool.or_eq_true,inv.empty,bit_]
        constructor
        · rintro (⟨i,lt',h⟩ | rfl)
          · exact ⟨i,by omega,h⟩
          · exact ⟨a.val,by omega,here,none_⟩
        · rintro ⟨i,lt',h,e⟩
          by_cases same : i = a.val
          · subst same; rw [here] at h; cases h; exact .inr rfl
          · exact .inl ⟨i,by omega,h,e⟩
      · rename_i some_
        obtain ⟨_,put',filled⟩ := unbind filled
        cases equal filled
        rw [inv.empty]
        constructor
        · rintro ⟨i,lt',h⟩; exact ⟨i,by omega,h⟩
        · rintro ⟨i,lt',h,e⟩
          have : i ≠ a.val := by rintro rfl; exact some_ (slot_.trans e)
          exact ⟨i,by omega,h,e⟩
    · have off := other _ lt
      rw [sets,List.getElem?_set_ne (by omega)]
      exact inv.outside j other

/-- The counts are how many names each shard has. -/
theorem counted (rows : Scattered inst l entry slot Good Inv) (few : l.length < 2^32) {n : Std.Usize} (all : n.val = l.length) {r : R} (start : Inv r) {out}
    (ran : scatter.count_shards inst r n = ok out) : Inv out.2 ∧ ∀ s < 16, ∃ x, out.1.val[s]? = some x ∧ x.val = before l s l.length := by
  unfold scatter.count_shards at ran
  have zero {m : Std.Usize} {s : Nat} (lt : s < m.val) : (Array.repeat m 0#u32).val[s]? = some 0#u32 := by
    simp [Array.repeat,lt]
  have := counting rows few _ rfl (by simp) start (fun s lt => ⟨0#u32,zero (by simpa using lt),by simp [before]⟩) ran
  rwa [all] at this

/-- The actual scatter loop places a file in ordered, disjoint intervals. -/
theorem scatteredAt {origin : Nat → Nat} (ranges : Intervals l origin) (rows : Scattered inst l entry slot Good Inv) (small : ∀ s ∈ l, s < 16) {n : Std.Usize} (all : n.val = l.length)
    {offsets : Std.Array Std.U32 17#usize} (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = origin s)
    {r : R} (start : Inv r) {sorted slots} {out} (ran : scatter.scatter inst r n offsets sorted slots = ok out) :
    (∀ i s, l[i]? = some s → out.2.2.1.val[origin s + before l s i]? = some (entry i)) ∧
      (∀ j, (∀ s < 16, j < origin s ∨ origin s + before l s l.length ≤ j) → out.2.2.1.val[j]? = sorted.val[j]?) ∧
      (∀ i < l.length, slot i ≠ 0#u32 → out.2.2.2.val[i]? = some (slot i)) ∧
      (∀ s, out.1.val.testBit s = true ↔ ∃ i, l[i]? = some s ∧ slot i = 0#u32) ∧ ∀ i < l.length, Good i := by
  unfold scatter.scatter at ran
  obtain ⟨_,done_⟩ := placing (old := slots.val) (initial := sorted.val) ranges rows small _ rfl (by simp) start (fun s lt => by
    obtain ⟨x,old,is⟩ := starts s (by omega)
    exact ⟨x,old,by simp [is,before]⟩) ⟨fun i lt => by simp at lt,fun i => by simp,fun s => by simp,fun i lt => by simp at lt,fun _ _ => rfl⟩ ran
  rw [all] at done_
  refine ⟨fun i s here => done_.sorted i (List.getElem?_eq_some_iff.mp here).1 s here,done_.outside,fun i lt some_ => by rw [done_.slots,ite_eq_left ⟨lt,some_⟩],fun s => ?_,done_.good⟩
  rw [done_.empty]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,(List.getElem?_eq_some_iff.mp h.1).1,h⟩⟩

/-- Shard `s` gets the places from `base l s` on, and they get the entries of its names in the order of the file. Names with
something for their slots get it there, and the result has the shards of the others. `offsets` are the sums of the
counts, as the theorem of this name in LinkScatterOffsets.lean says. -/
theorem scattered (rows : Scattered inst l entry slot Good Inv) (small : ∀ s ∈ l, s < 16) (few : l.length < 2^32) {n : Std.Usize} (all : n.val = l.length)
    {offsets : Std.Array Std.U32 17#usize} (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = base l s)
    {r : R} (start : Inv r) {sorted slots} {out} (ran : scatter.scatter inst r n offsets sorted slots = ok out) :
    (∀ i s, l[i]? = some s → out.2.2.1.val[base l s + before l s i]? = some (entry i)) ∧
      (∀ i < l.length, slot i ≠ 0#u32 → out.2.2.2.val[i]? = some (slot i)) ∧
      (∀ s, out.1.val.testBit s = true ↔ ∃ i, l[i]? = some s ∧ slot i = 0#u32) ∧ ∀ i < l.length, Good i := by
  obtain ⟨placed,_,rest⟩ := scatteredAt (Intervals.adjacent few) rows small all starts start ran
  exact ⟨placed,rest⟩

/-- Reading a shard from an arbitrary starting position preserves file order. -/
theorem listedAt {α : Type} {l : List Nat} {row f : Nat → α} (s lo : Nat)
    (placed : ∀ i, l[i]? = some s → row (lo + before l s i) = f i) :
    ((List.range' lo (before l s l.length)).map row) =
      ((List.range l.length).filter fun i => l[i]? == some s).map f := by
  have go (k : Nat) (le : k ≤ l.length) : ((List.range' lo (before l s k)).map row) = ((List.range k).filter fun i => l[i]? == some s).map f := by
    induction k with
    | zero => simp [before]
    | succ k ih =>
      have here := List.getElem?_eq_getElem (show k < l.length by omega)
      rw [before_next here,List.range_succ,List.filter_append,List.map_append,← ih (by omega)]
      by_cases e : l[k] = s
      · rw [ite_eq_left e,← List.range'_append_1,List.map_append]
        have : row (lo + before l s k) = f k := placed k (by rw [here,e])
        simp [here,e,this]
      · simp [here,e]
  exact go _ (Nat.le_refl _)

/-- What the places of a shard hold, if the place of name `i` holds `f i`. -/
theorem listed {α : Type} {l : List Nat} {row f : Nat → α} (s : Nat)
    (placed : ∀ i, l[i]? = some s → row (base l s + before l s i) = f i) :
    ((List.range' (base l s) (base l (s+1) - base l s)).map row) = ((List.range l.length).filter fun i => l[i]? == some s).map f := by
  rw [base_next,Nat.add_sub_cancel_left]
  exact listedAt s _ placed

#print axioms Intervals.adjacent
#print axioms scatteredAt
#print axioms listedAt
#print axioms counted
#print axioms scattered
#print axioms listed
end bald_resolve_names

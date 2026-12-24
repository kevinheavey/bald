import InputParse
import ParseLoops

/-! Bald sorts the section groups of an object by the shard of their name.
Each shard gets the positions of its groups in the order of the file. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse
open bald_input_parse_groups
variable {σ : Type} [Foreign σ]
open bald_input_types (ComdatGroup ComdatGroupId)

/-- The groups of shard `s` before position `k`. -/
def mine (l : List Nat) (s k : Nat) : List Nat := (List.range k).filter fun i => l[i]? == some s

/-- The groups of all shards below `s`. -/
def base (l : List Nat) (s : Nat) : Nat := ((List.range s).map fun t => (mine l t l.length).length).sum

theorem mine_next (l : List Nat) (s k : Nat) : mine l s (k+1) = mine l s k ++ if l[k]? = some s then [k] else [] := by
  unfold mine
  rw [List.range_succ,List.filter_append]
  by_cases h : l[k]? = some s <;> simp [h]

theorem mine_few (l : List Nat) (s k : Nat) : (mine l s k).length ≤ k := by
  unfold mine
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem mine_mono (l : List Nat) (s : Nat) {j k : Nat} (h : j ≤ k) : (mine l s j).length ≤ (mine l s k).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [mine_next,List.length_append]; omega

theorem mine_below {l : List Nat} {s k : Nat} (here : l[k]? = some s) : (mine l s k).length < (mine l s l.length).length := by
  have lt : k < l.length := (List.getElem?_eq_some_iff.mp here).1
  have := mine_mono l s (show k+1 ≤ l.length from lt)
  rw [mine_next] at this
  simp [here] at this
  omega

theorem base_next (l : List Nat) (s : Nat) : base l (s+1) = base l s + (mine l s l.length).length := by
  simp [base,List.range_succ]

theorem base_mono (l : List Nat) {s t : Nat} (h : s ≤ t) : base l s ≤ base l t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [base_next]; omega

/-- Every group belongs to one shard. -/
theorem base_all {l : List Nat} (small : ∀ s ∈ l, s < 16) : base l 16 = l.length := by
  have part (k : Nat) (h : k ≤ l.length) : ((List.range 16).map fun t => (mine l t k).length).sum = k := by
    induction k with
    | zero => simp [mine]
    | succ k ih =>
      have here := List.getElem?_eq_getElem (show k < l.length by omega)
      have lt := small _ (List.getElem_mem (show k < l.length by omega))
      generalize l[k] = s at here lt
      have one : ∀ t, (mine l t (k+1)).length = (mine l t k).length + if t = s then 1 else 0 := by
        intro t
        rw [mine_next,here]
        by_cases e : t = s
        · subst e; simp
        · simp [e,Ne.symm e]
      simp only [one,List.sum_map_add,ih (by omega)]
      have : ∀ s : Fin 16, ((List.range 16).map fun t => if t = s.val then 1 else 0).sum = 1 := by decide
      rw [this ⟨s,lt⟩]
  exact part _ (Nat.le_refl _)

/-- The shards of these groups. -/
def shards (groups : Slice ComdatGroup) : List Nat := groups.val.map (·.shard.val)

theorem shard_ok {g : ComdatGroup} {i} (h : ComdatGroup.shard_index g = ok i) : i.val = g.shard.val := by
  unfold ComdatGroup.shard_index at h
  rw [← same h,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le g.shard.hBounds (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]))

/-- What the first loop has counted. -/
def Counts (groups : Slice ComdatGroup) (x : core.slice.iter.Iter ComdatGroup × Std.Array Std.U32 16#usize) : Prop :=
  x.1.slice = groups ∧ x.1.i ≤ groups.val.length ∧
    ∀ s < 16, ∃ n, x.2.val[s]? = some n ∧ n.val = (mine (shards groups) s x.1.i).length

theorem count_step {groups : Slice ComdatGroup} (few : groups.val.length < 2^32) : ∀ x y, Counts groups x →
    (match x with | (it,counts) => by_shard_loop0.body it counts) = ok (.cont y) →
    Counts groups y ∧ groups.val.length - y.1.i < groups.val.length - x.1.i := by
  rintro ⟨it,c⟩ y ⟨whole,le,inv⟩ step
  simp only [by_shard_loop0.body] at step
  peel step with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨g,rfl,here,rfl⟩ := take_ok next
  · simp at step
  rw [whole] at here
  have lt := (List.getElem?_eq_some_iff.mp here).1
  peel step with i shard
  peel step with a got
  peel step with b sum
  peel step with d wrote
  cases same step
  have place := shard_ok shard
  have old := index_ok got
  have new := update_ok wrote
  refine ⟨⟨whole,lt,fun s small => ?_⟩,by dsimp only at *; omega⟩
  obtain ⟨n,get,count⟩ := inv s small
  have now : (shards groups)[it.i]? = some g.shard.val := by simp [shards,here]
  dsimp only at *
  rw [new.2,put new.1,mine_next,now]
  by_cases e : i.val = s
  · subst e
    rw [old] at get
    cases get
    have room := mine_few (shards groups) i.val it.i
    have fits : a.val + 1 < 2^32 := by have := few; omega
    have total : b.val = a.val + 1 := by sum32 sum using fits
    exact ⟨b,by simp,by rw [total,count]; simp [place]⟩
  · exact ⟨n,by simp [e,get],by rw [count]; simp [show ¬g.shard.val = s by omega]⟩

theorem counted {groups : Slice ComdatGroup} {it counts out} (few : groups.val.length < 2^32) (at_ : it = ⟨groups,0⟩)
    (zero : ∀ s < 16, counts.val[s]? = some 0#u32) (h : by_shard_loop0 it counts = ok out) :
    ∀ s < 16, ∃ n, out.val[s]? = some n ∧ n.val = (mine (shards groups) s groups.val.length).length := by
  subst at_
  refine loop_ok (Inv := Counts groups)
    (left := fun x => groups.val.length - x.1.i)
    (Post := fun out => ∀ s < 16, ∃ n, out.val[s]? = some n ∧ n.val = (mine (shards groups) s groups.val.length).length)
    (count_step few) ?_ _ _ ⟨rfl,Nat.zero_le _,fun s lt => ⟨_,zero s lt,by simp [mine]⟩⟩ h
  · rintro ⟨it,c⟩ z ⟨whole,le,inv⟩ step
    simp only [by_shard_loop0.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,done⟩ | ⟨g,rfl,here,rfl⟩ := take_ok next
    · cases same step
      rw [whole] at done
      have : it.i = groups.val.length := by dsimp only at *; omega
      rw [← this]; exact inv
    · peel step with i shard
      peel step with a got
      peel step with b sum
      peel step with d wrote
      simp at step

/-- Where the shards start, up to the position of the second loop. -/
def Starts (groups : Slice ComdatGroup) (x : core.ops.range.Range Std.Usize × Std.Array Std.U32 17#usize) : Prop :=
  x.1.end.val = 16 ∧ x.1.start.val ≤ 16 ∧ ∀ s ≤ x.1.start.val, ∃ n, x.2.val[s]? = some n ∧ n.val = base (shards groups) s

theorem start_step {groups : Slice ComdatGroup} {counts : Std.Array Std.U32 16#usize} (few : base (shards groups) 16 < 2^32)
    (many : ∀ s < 16, ∃ n, counts.val[s]? = some n ∧ n.val = (mine (shards groups) s groups.val.length).length) : ∀ x y, Starts groups x →
    (match x with | (it,offsets) => by_shard_loop1.body counts it offsets) = ok (.cont y) →
    Starts groups y ∧ 16 - y.1.start.val < 16 - x.1.start.val := by
  have length : (shards groups).length = groups.val.length := by simp [shards]
  unfold Starts
  rintro ⟨it,c⟩ y ⟨stop,le,inv⟩ step
  simp only [by_shard_loop1.body] at step
  peel step with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨rfl,lt,same_,one⟩ := ParseRun.range_ok next
  · simp at step
  peel step with a got
  peel step with b more
  peel step with sum total
  peel step with j above
  peel step with d wrote
  cases same step
  dsimp only at *
  have new := update_ok wrote
  have next_ : j.val = it.start.val + 1 := by sum above under 16#usize
  refine ⟨⟨same_ ▸ stop,by omega,fun s small => ?_⟩,by omega⟩
  rw [new.2,put new.1]
  by_cases e : j.val = s
  · obtain ⟨n,get,is⟩ := inv it.start.val (Nat.le_refl _)
    obtain ⟨m,get',is'⟩ := many it.start.val (by omega)
    cases (index_ok got).symm.trans get
    cases (index_ok more).symm.trans get'
    have below := base_mono (shards groups) (show it.start.val + 1 ≤ 16 by omega)
    rw [base_next,length] at below
    have fits : a.val + b.val < 2^32 := by have := few; omega
    have total_ : sum.val = a.val + b.val := by sum32 total using fits
    exact ⟨sum,by simp [e],by rw [total_,is,is',← e,next_,base_next,length]⟩
  · obtain ⟨n,get,is⟩ := inv s (by omega)
    exact ⟨n,by simp [e,get],is⟩

/-- Where each shard starts: behind the groups of the shards before it. -/
theorem started {groups : Slice ComdatGroup} {counts offsets out} (few : base (shards groups) 16 < 2^32)
    (many : ∀ s < 16, ∃ n, counts.val[s]? = some n ∧ n.val = (mine (shards groups) s groups.val.length).length)
    (zero : offsets.val[0]? = some 0#u32)
    (h : by_shard_loop1 { start := 0#usize, «end» := bald_input_types.NAME_SHARDS } counts offsets = ok out) :
    ∀ s ≤ 16, ∃ n, out.val[s]? = some n ∧ n.val = base (shards groups) s := by
  have sixteen : (bald_input_types.NAME_SHARDS).val = 16 := by simp [bald_input_types.NAME_SHARDS]
  refine loop_ok (Inv := Starts groups)
    (left := fun x => 16 - x.1.start.val)
    (Post := fun out => ∀ s ≤ 16, ∃ n, out.val[s]? = some n ∧ n.val = base (shards groups) s)
    (start_step few many) ?_ _ _ ⟨sixteen,by simp,fun s le => ⟨_,by simpa [show s = 0 by simpa using le] using zero,by simp [show s = 0 by simpa using le,base]⟩⟩ h
  · rintro ⟨it,c⟩ z ⟨stop,le,inv⟩ step
    simp only [by_shard_loop1.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,done⟩ | ⟨rfl,_⟩ := ParseRun.range_ok next
    · cases same step
      dsimp only at *
      rw [show it.start.val = 16 by omega] at inv
      exact inv
    · peel step with a got
      peel step with b more
      peel step with sum total
      peel step with j above
      peel step with d wrote
      simp at step

/-- What the last loop has written before position `k`. -/
structure Placed (l : List Nat) (k : Nat) (order : Slice ComdatGroupId) (cursor : Std.Array Std.U32 17#usize) : Prop where
  size : order.val.length = l.length
  next : ∀ s < 16, ∃ n, cursor.val[s]? = some n ∧ n.val = base l s + (mine l s k).length
  held : ∀ s < 16, ∀ j p, (mine l s k)[j]? = some p → ∃ g, order.val[base l s + j]? = some g ∧ g.val = p

theorem numbered {k : Std.Usize} {g} (small : k.val < 2^32) (h : ComdatGroupId.from_usize_unchecked k = ok g) : g.val = k.val := by
  unfold ComdatGroupId.from_usize_unchecked at h
  have narrow : (UScalar.cast .U32 k : Std.U32).val = k.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt small
  repeat (peel h with x e)
  rw [← same h]
  rw [← same e]
  exact narrow

theorem Placed.step {l : List Nat} (small : ∀ s ∈ l, s < 16) {k s : Nat} {order order' : Slice ComdatGroupId}
    {cursor cursor' : Std.Array Std.U32 17#usize} (p : Placed l k order cursor) (here : l[k]? = some s)
    {n n' : Std.U32} (at_ : cursor.val[s]? = some n) (more : n'.val = n.val + 1) {g : ComdatGroupId} (is : g.val = k)
    (wrote : n.val < order.val.length ∧ order'.val = order.val.set n.val g)
    (moved : s < cursor.val.length ∧ cursor'.val = cursor.val.set s n') : Placed l (k+1) order' cursor' := by
  have lt := small s (List.mem_of_getElem? here)
  obtain ⟨m,get,place⟩ := p.next s lt
  cases at_.symm.trans get
  constructor
  · rw [wrote.2,List.length_set,p.size]
  · intro t small_
    obtain ⟨m,get,place_⟩ := p.next t small_
    rw [moved.2,put moved.1,mine_next,here]
    by_cases e : s = t
    · subst e
      exact ⟨n',by simp,by simp [more,place]; omega⟩
    · exact ⟨m,by simp [e,get],by simp [e,place_]⟩
  · intro t small_ j q get
    rw [mine_next,here] at get
    rw [wrote.2,put wrote.1]
    by_cases e : s = t
    · subst e
      simp only [ite_true] at get
      rw [List.getElem?_append] at get
      split at get
      · rename_i lt'
        rw [ite_eq_right (by omega)]
        exact p.held s lt j q get
      · rename_i no
        have : j = (mine l s k).length := by
          by_contra ne
          rw [List.getElem?_eq_none (by simp; omega)] at get
          cases get
        subst this
        simp at get
        exact ⟨g,by simp [place],by omega⟩
    · simp only [Option.some.injEq,e,ite_false,List.append_nil] at get
      have within := (List.getElem?_eq_some_iff.mp get).1
      have below := mine_mono l t (show k ≤ l.length from Nat.le_of_lt (List.getElem?_eq_some_iff.mp here).1)
      have mine_ := mine_below here
      have a := base_next l t
      have b := base_next l s
      have : n.val ≠ base l t + j := by
        rcases Nat.lt_or_gt_of_ne e with h | h
        · have := base_mono l (show s+1 ≤ t from h); omega
        · have := base_mono l (show t+1 ≤ s from h); omega
      rw [ite_eq_right this]
      exact p.held t small_ j q get

/-- The state of the third loop. -/
def Places (groups : Slice ComdatGroup)
    (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter ComdatGroup) × Slice ComdatGroupId × Std.Array Std.U32 17#usize) : Prop :=
  ∃ k ≤ groups.val.length, Before groups k x.1 ∧ Placed (shards groups) k x.2.1 x.2.2

theorem order_step {groups : Slice ComdatGroup} (small : ∀ g ∈ groups.val, g.shard.val < 16) (few : groups.val.length < 2^32) :
    ∀ x y, Places groups x → (match x with | (it,order,cursor) => by_shard_loop2.body it order cursor) = ok (.cont y) →
    Places groups y ∧ groups.val.length - y.1.count.val < groups.val.length - x.1.count.val := by
  have length : (shards groups).length = groups.val.length := by simp [shards]
  have small_ : ∀ s ∈ shards groups, s < 16 := by simpa [shards] using small
  rintro ⟨it,ids,c⟩ y ⟨k,le,here,inv⟩ step
  simp only [by_shard_loop2.body] at step
  peel step with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,g,rfl,pos,this,there⟩ := next_ok here next
  · simp at step
  peel step with s shard
  peel step with id number
  peel step with n got
  peel step with w wide
  peel step with d wrote
  peel step with n' more
  peel step with c' moved
  cases same step
  have lt := (List.getElem?_eq_some_iff.mp this).1
  have now : (shards groups)[k]? = some s.val := by simp [shards,this,shard_ok shard]
  have wide_ : w.val = n.val := by rw [← same wide]; exact widened n
  have store := slot_ok wrote
  have fits : n.val + 1 < 2^32 := by
    have a := store.1
    have b := inv.size
    dsimp only at a b
    omega
  have more_ : n'.val = n.val + 1 := by sum32 more using fits
  refine ⟨⟨k+1,lt,there,inv.step small_ now (index_ok got) more_ ((numbered (by omega) number).trans pos)
    (wide_ ▸ store) (update_ok moved)⟩,?_⟩
  have a := here.2
  have b := there.2
  dsimp only at *
  omega

theorem placed {groups : Slice ComdatGroup} (small : ∀ g ∈ groups.val, g.shard.val < 16) (few : groups.val.length < 2^32)
    {it order cursor out} (at_ : Before groups 0 it) (start : Placed (shards groups) 0 order cursor)
    (h : by_shard_loop2 it order cursor = ok out) : ∃ c, Placed (shards groups) groups.val.length out c := by
  refine loop_ok (Inv := Places groups)
    (left := fun x => groups.val.length - x.1.count.val)
    (Post := fun out => ∃ c, Placed (shards groups) groups.val.length out c)
    (order_step small few) ?_ _ _ ⟨0,Nat.zero_le _,at_,start⟩ h
  · rintro ⟨it,ids,c⟩ z ⟨k,le,here,inv⟩ step
    simp only [by_shard_loop2.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,done⟩ | ⟨i,g,rfl,pos,this,there⟩ := next_ok here next
    · cases same step
      rw [← show k = groups.val.length by omega]
      exact ⟨c,inv⟩
    · peel step with s shard
      peel step with id number
      peel step with n got
      peel step with w wide
      peel step with d wrote
      peel step with n' more
      peel step with c' moved
      simp at step

/-- Each shard lists its groups in the order of the file. -/
theorem sharded {storage} {groups : Slice ComdatGroup} {order offsets} (small : ∀ g ∈ groups.val, g.shard.val < 16)
    (few : groups.val.length < 2^32) (h : by_shard (σ := σ) storage groups = ok (order,offsets)) :
    ∀ sh < 16, ∃ start stop, offsets.val[sh]? = some start ∧ offsets.val[sh+1]? = some stop ∧
      start.val ≤ stop.val ∧ stop.val ≤ order.val.length ∧
      ((order.val.take stop.val).drop start.val).map (·.val) =
        (List.range groups.val.length).filter fun k => (groups.val[k]?).any fun g => g.shard.val == sh := by
  have length : (shards groups).length = groups.val.length := by simp [shards]
  have small_ : ∀ s ∈ shards groups, s < 16 := by simpa [shards] using small
  unfold by_shard at h
  dsimp only at h
  peel h with it into
  peel h with counts first
  peel h with starts second
  peel h with blank fresh
  peel h with i1 iter
  peel h with it2 enum
  peel h with ids third
  peel h with kept box
  cases same h
  have many := counted few (same into).symm (fun s lt => by interval_cases s <;> simp [Array.repeat]) first
  have begins := started (by rw [base_all small_,length]; exact few) many (by simp [Array.repeat]) second
  obtain ⟨all,top,total⟩ := begins 16 (Nat.le_refl _)
  rw [base_all small_,length] at total
  have at_ : Before groups 0 it2 := by
    cases same iter
    cases same enum
    exact ⟨rfl,rfl⟩
  have size : blank.val.length = groups.val.length := by
    cases same fresh
    simp
  obtain ⟨c,done⟩ := placed small few at_ ⟨by rw [size,length],fun s lt => by
      obtain ⟨n,get,is⟩ := begins s (by omega)
      exact ⟨n,get,by simp [is,mine]⟩,fun s _ j p get => by simp [mine] at get⟩ third
  cases same box
  intro sh lt
  obtain ⟨a,ga,ia⟩ := begins sh (by omega)
  obtain ⟨b,gb,ib⟩ := begins (sh+1) (by omega)
  have next_ := base_next (shards groups) sh
  have top_ := base_mono (shards groups) (show sh+1 ≤ 16 from lt)
  rw [base_all small_] at top_
  refine ⟨a,b,ga,gb,by omega,by rw [done.size]; omega,?_⟩
  have shape : ((List.range groups.val.length).filter fun k => (groups.val[k]?).any fun g => g.shard.val == sh) =
      mine (shards groups) sh groups.val.length := by
    unfold mine
    refine List.filter_congr fun k mem => ?_
    have lt := List.mem_range.mp mem
    simp [shards,List.getElem?_eq_getElem lt]
  rw [shape]
  rw [length] at next_
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map,List.getElem?_drop,List.getElem?_take]
  by_cases within : j < (mine (shards groups) sh groups.val.length).length
  · obtain ⟨g,get,is⟩ := done.held sh lt j _ (List.getElem?_eq_getElem within)
    rw [ite_eq_left (by omega),ia,get,List.getElem?_eq_getElem within]
    simp [is]
  · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]
    rfl

#print axioms sharded
end bald_input_parse

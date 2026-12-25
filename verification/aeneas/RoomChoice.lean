import Settled
import LinkAllocation

/-! Which free place a section gets: `give` and `take` keep the set and the remembered miss as `LinkAllocation` does, so its
`choice` and `refusal` hold for the shipped code. A section gets the first of the 64 smallest places with room for it. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map bald_elf_replace_spans LinkAllocation LinkAllocation.Extracted
open PartialLoop (Gives)
open OwnRooms (rooms Tidy key key_same G Ord)
namespace RoomChoice

def request (q : Std.U64 × Alignment) : Mir.Request := ⟨q.1.val,q.2.inner.val.val⟩

def bucket (f : FreeRooms) : Bucket := ⟨(rooms f).map room,f.last_miss.map request⟩

private def rank (r : Mir.Room) : Nat := r.size * 2^64 + r.start

private instance : Std.Irrefl (fun a b => rank a < rank b) := ⟨fun _ => Nat.lt_irrefl _⟩
private instance : Std.Antisymm (fun a b => rank a < rank b) := ⟨fun _ _ x y => absurd x (Nat.lt_asymm y)⟩

private theorem room_same {a b : Room} (h : room a = room b) : a = b := by
  apply key_same
  simp only [room,Mir.Room.mk.injEq] at h
  simp [key,h]

private theorem insert_spec (r : Mir.Room) (small : r.start < 2^64) (l : List Mir.Room) (sorted : l.Pairwise fun a b => rank a < rank b)
    (low : ∀ x ∈ l, x.start < 2^64) :
    (insertRoom r l).Pairwise (fun a b => rank a < rank b) ∧ ∀ x, x ∈ insertRoom r l ↔ x = r ∨ x ∈ l := by
  induction l with
  | nil => simp [insertRoom]
  | cons y l ih =>
    rw [List.pairwise_cons] at sorted
    rw [List.forall_mem_cons] at low
    obtain ⟨order,mem⟩ := ih sorted.2 low.2
    rw [insertRoom]
    split
    · rename_i eq
      subst eq
      exact ⟨List.pairwise_cons.mpr sorted,by simp⟩
    split
    · rename_i before
      have lt : rank r < rank y := by unfold rank; omega
      exact ⟨List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · exact lt
        · exact Nat.lt_trans lt (sorted.1 x h),List.pairwise_cons.mpr sorted⟩,by simp⟩
    · rename_i ne after
      have lt : rank y < rank r := by
        have : ¬ (r.size = y.size ∧ r.start = y.start) := fun ⟨a,b⟩ => ne (by cases r; cases y; simp_all)
        unfold rank; omega
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_,order⟩,fun x => by simp only [List.mem_cons,mem]; tauto⟩
      rcases (mem x).mp hx with rfl | h
      · exact lt
      · exact sorted.1 x h

/-- The places of a map in their order. -/
private abbrev listed (m : BTreeMap Room Unit alloc.alloc.Global) : List Mir.Room := (m.entries.map Prod.fst).map room

private theorem ordered {m : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) :
    (listed m).Pairwise fun a b => rank a < rank b := by
  rw [List.pairwise_map,List.pairwise_map]
  exact sorted

private theorem low (m : BTreeMap Room Unit alloc.alloc.Global) : ∀ x ∈ listed m, x.start < 2^64 := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact r.start.bv.isLt

private theorem mem_listed (m : BTreeMap Room Unit alloc.alloc.Global) (x : Room) : room x ∈ listed m ↔ x ∈ m.entries.map Prod.fst :=
  ⟨fun h => by obtain ⟨y,hy,eq⟩ := List.mem_map.mp h; exact room_same eq ▸ hy,List.mem_map_of_mem⟩

private theorem insert_exact {m m' : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) {r : Room} {b : Bool}
    (few : m.entries.length < Std.Usize.max)
    (ran : alloc.collections.btree.set.BTreeSet.insert G Ord m r = ok (b,m')) :
    Ordered key m'.entries ∧ listed m' = insertRoom (room r) (listed m) := by
  obtain ⟨o,n,run,sorted',_,_,mem⟩ := OwnRooms.inserted sorted r few
  have is := OwnRooms.set_insert run
  obtain rfl : n = m' := by rw [is] at ran; simp at ran; exact ran.2
  obtain ⟨order,has⟩ := insert_spec (room r) r.start.bv.isLt (listed m) (ordered sorted) (low m)
  refine ⟨sorted',(ordered sorted').eq_of_mem_iff order fun x => ?_⟩
  rw [has]
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rcases (mem y).mp hy with rfl | h
    · exact .inl rfl
    · exact .inr (List.mem_map_of_mem h)
  · rintro (rfl | h)
    · exact List.mem_map_of_mem ((mem r).mpr (.inl rfl))
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem ((mem y).mpr (.inr hy))

private theorem remove_exact {m m' : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) {r : Room} {b : Bool}
    (ran : alloc.collections.btree.set.BTreeSet.remove G (core.borrow.Borrow.Blanket Room) Ord Ord m r = ok (b,m')) :
    Ordered key m'.entries ∧ (r ∈ m.entries.map Prod.fst → m'.entries.length < m.entries.length) ∧
      listed m' = (listed m).erase (room r) := by
  obtain ⟨o,n,run,sorted',_,_,short,mem⟩ := OwnRooms.removed sorted r
  have is := OwnRooms.set_remove run
  obtain rfl : n = m' := by rw [is] at ran; simp at ran; exact ran.2
  refine ⟨sorted',short,(ordered sorted').eq_of_mem_iff ((ordered sorted).sublist List.erase_sublist) fun x => ?_⟩
  rw [(ordered sorted).nodup.mem_erase_iff]
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨ne,old⟩ := (mem y).mp hy
    exact ⟨fun h => ne (room_same h),List.mem_map_of_mem old⟩
  · rintro ⟨ne,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem ((mem y).mpr ⟨fun h => ne (h ▸ rfl),hy⟩)

/-- **A place is given back** to the set, and a miss that it could change is forgotten. -/
theorem give_exact {f : FreeRooms} (tidy : Tidy f) (r : Room) (stop : r.start.val + r.size.val < Mir.bound)
    (few : (rooms f).length < Std.Usize.max) :
    Gives (f.give r) fun f' => bucket f' = give (bucket f) (room r) := by
  unfold FreeRooms.give
  refine Gives.step fun ⟨b,m⟩ ran => Gives.step fun forget asked => ?_
  obtain ⟨_,is⟩ := insert_exact tidy.sorted (by simpa [rooms] using few) ran
  have forget_ : forget = (bucket f).miss.any (Mir.invalidate (room r)) := by
    cases miss : f.last_miss with
    | none =>
      rw [miss] at asked
      simp only [core.option.Option.is_some_and,ok.injEq] at asked
      simp [bucket,miss,← asked]
    | some e =>
      rw [miss] at asked
      have asked : ok (decide (r.size ≥ e.1)) = ok forget := asked
      simp only [ok.injEq] at asked
      simp [bucket,miss,Mir.invalidate,room,request,← asked]
  rw [give,ite_eq_left (show (room r).start + (room r).size < Mir.bound from stop),← forget_]
  cases forget <;> exact Gives.ret (by simp only [bucket,rooms] at is ⊢; simp [is])

/-- A search gives what the first item with an answer does. -/
private theorem search_exact {I T B P : Type} (it : core.iter.traits.iterator.Iterator I T) (f : core.ops.function.FnMut P T (Option B)) (p : P)
    (g : T → Option B) {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs) (does : ∀ x ∈ xs, f.call_mut p x = ok (g x,p)) :
    ∃ j, core.iter.traits.iterator.Iterator.find_map.default it f i p = ok (xs.findSome? g,j) := by
  induction read with
  | @nil i j stop =>
    refine ⟨j,?_⟩
    unfold core.iter.traits.iterator.Iterator.find_map.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    have run := does x (by simp)
    cases answer : g x with
    | some b =>
      refine ⟨j,?_⟩
      unfold core.iter.traits.iterator.Iterator.find_map.default
      rw [loop.eq_def]
      simp [step,run,answer]
    | none =>
      obtain ⟨k,run'⟩ := ih fun x mem => does x (by simp [mem])
      refine ⟨k,?_⟩
      simp only [List.findSome?,answer]
      rw [← run']
      unfold core.iter.traits.iterator.Iterator.find_map.default
      conv_lhs => rw [loop.eq_def]
      simp [step,run,answer]

/-- The places in the range from `n` are those of at least `n` bytes. -/
private theorem from_size (m : BTreeMap Room Unit alloc.alloc.Global) (n : Std.U64) (there : m.allocated = false → m.entries = []) :
    alloc.collections.btree.set.BTreeSet.range G Ord (core.borrow.Borrow.Blanket Room) Ord (core.ops.range.BoundsRangeFrom Room) m
      ⟨⟨n,0#u64⟩⟩ = ok ⟨m.entries.filter fun e => decide (n.val ≤ e.1.size.val)⟩ := by
  have kept : ∀ l : List (Room × Unit), between (core.borrow.Borrow.Blanket Room) Ord (.Included ⟨n,0#u64⟩) .Unbounded l =
      ok (l.filter fun e => decide (n.val ≤ e.1.size.val)) := by
    intro l
    induction l with
    | nil => rfl
    | cons y l ih =>
      have above_ : above Ord (.Included ⟨n,0#u64⟩) y.1 = ok (compare (key y.1) (key ⟨n,0#u64⟩) != .lt) :=
        (Straight.pass (OwnRooms.compares y.1 ⟨n,0#u64⟩) _).trans rfl
      have at_ : (compare (key y.1) (key ⟨n,0#u64⟩) != .lt) = decide (n.val ≤ y.1.size.val) := by
        have : y.1.start.val < 2^64 := y.1.start.bv.isLt
        rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne,ne_eq,Nat.compare_eq_lt,decide_eq_true_eq,key]
        simp only [UScalar.ofNatCore_val_eq]
        omega
      simp only [between,core.borrow.Borrow.Blanket.borrow,bind_ok,above_,below,ih,ite_true,at_,List.filter_cons]
      split <;> simp_all
  show BTreeMap.range G Ord (core.borrow.Borrow.Blanket Room) Ord (core.ops.range.BoundsRangeFrom Room) m _ = _
  cases has : m.allocated with
  | false => simp [BTreeMap.range,has,there has]
  | true =>
    simp [BTreeMap.range,has,core.ops.range.BoundsRangeFrom.start_bound,core.ops.range.BoundsRangeFrom.end_bound,validate,kept]

/-- What is left of a place goes back only if it has 16 bytes. -/
private theorem finish {m : BTreeMap Room Unit alloc.alloc.Global} (sorted : Ordered key m.entries) (few : m.entries.length < Std.Usize.max)
    (p : Std.U64) (tail : Room) :
    Gives (if tail.size ≥ 16#u64 then do
        let (_,s) ← alloc.collections.btree.set.BTreeSet.insert G Ord m tail
        ok (some p,(⟨s,none⟩ : FreeRooms))
      else ok (some p,⟨m,none⟩)) fun r => r.1 = some p ∧
        bucket r.2 = ⟨if Mir.retain (room tail) then insertRoom (room tail) (listed m) else listed m,none⟩ := by
  have keep : Mir.retain (room tail) = decide (tail.size ≥ 16#u64) := by simp [Mir.retain,Mir.sliver,room]
  rw [keep]
  split
  · rename_i big
    refine Gives.step fun ⟨b,s⟩ ran => Gives.ret ⟨rfl,?_⟩
    simp only [bucket,rooms,Option.map_none,decide_eq_true big,ite_true]
    rw [← (insert_exact sorted few ran).2]
  · rename_i small
    exact Gives.ret ⟨rfl,by simp [bucket,rooms,small]⟩

/-- **A section gets the first of the 64 smallest places with room for it**, from the start of that place. What is left goes back
if it has 16 bytes. A request that found nothing is remembered, and gets no search while no place came or went. -/
theorem take_exact {f : FreeRooms} (tidy : Tidy f) (n : Std.U64) (a : Alignment) (few : (rooms f).length ≤ Std.Usize.max) :
    Gives (f.take n a) fun r => r.1.map (·.val) = (take (bucket f) (request (n,a))).1.map (·.base) ∧
      bucket r.2 = (take (bucket f) (request (n,a))).2 := by
  have few : f.rooms.entries.length ≤ Std.Usize.max := by simpa [rooms] using few
  have place_ : ∀ r ∈ rooms f, ∃ o, r.place n a = ok o ∧ o.map (cut r) = Mir.place (request (n,a)) (room r) := fun r mem =>
    returns (place r n a (tidy.ends r mem))
  unfold FreeRooms.take
  refine Gives.step fun b asked => ?_
  have asked : b = decide ((bucket f).miss = some (request (n,a))) := by
    cases miss : f.last_miss with
    | none =>
      rw [miss] at asked
      simp only [core.option.PartialEqOption.eq,ok.injEq] at asked
      simp [bucket,miss,← asked]
    | some e =>
      obtain ⟨u,v⟩ := e
      rw [miss] at asked
      simp only [core.option.PartialEqOption.eq,core.tuple.PartialEqPair.eq] at asked
      obtain ⟨c,first,asked⟩ := PartialLoop.bound asked
      have first : ok (decide (u = n)) = ok c := first
      have asked : (if c then ok (decide (v.inner.val = a.inner.val)) else ok false) = ok b := asked
      simp only [ok.injEq] at first
      have same : (bucket f).miss = some (request (n,a)) ↔ u = n ∧ v.inner.val = a.inner.val := by
        simp only [bucket,miss,request,Option.map_some,Option.some.injEq,Mir.Request.mk.injEq]
        exact ⟨fun h => ⟨UScalar.eq_of_val_eq h.1,UScalar.eq_of_val_eq h.2⟩,fun h => ⟨congrArg _ h.1,congrArg _ h.2⟩⟩
      rw [Bool.eq_iff_iff,decide_eq_true_eq,same]
      subst first
      by_cases h : u = n <;> simp [h] at asked <;> simp [h,← asked]
  rw [take]
  subst asked
  split
  · rename_i hit
    rw [ite_eq_left (by simpa using hit)]
    exact Gives.ret ⟨rfl,rfl⟩
  rename_i miss
  rw [ite_eq_right (by simpa using miss)]
  simp only [alloc.collections.btree.set.BTreeSet.first,bind_ok]
  cases entries : f.rooms.entries with
  | nil =>
    rw [ite_eq_left (by simp [bucket,rooms,entries])]
    simp only [List.head?_nil,Option.map_none,core.option.Try.branch,bind_ok]
    refine Gives.step fun o none_ => ?_
    have none_ : ok (none : Option Std.U64) = ok o := none_
    simp only [ok.injEq] at none_
    subst none_
    exact Gives.ret ⟨rfl,rfl⟩
  | cons e rest =>
    rw [ite_eq_right (by simp [bucket,rooms,entries])]
    have mem : e.1 ∈ rooms f := by simp [rooms,entries]
    have all : (bucket f).rooms = room e.1 :: (rest.map Prod.fst).map room := by simp [bucket,rooms,entries]
    have sorted := tidy.sorted
    rw [Ordered,entries,List.pairwise_cons] at sorted
    obtain ⟨o,run,is⟩ := place_ e.1 mem
    simp only [List.head?_cons,Option.map_some,core.option.Try.branch,bind_ok,run]
    rw [all,search]
    simp only [← is]
    cases o with
    | some t =>
      obtain ⟨p,tail⟩ := t
      simp only [alloc.collections.btree.set.BTreeSet.pop_first,entries,List.tail_cons,bind_ok,Option.map_some,cut,List.erase_cons_head]
      refine (finish (m := ⟨rest,f.rooms.allocated⟩) sorted.2 (by simp [entries] at few ⊢; omega) p tail).imp ?_
      rintro ⟨x,g⟩ ⟨at_,is⟩
      exact ⟨by rw [show x = _ from at_]; rfl,is⟩
    | none =>
      simp only [Option.map_none]
      rw [from_size f.rooms n tidy.fresh,bind_ok]
      simp only [core.iter.traits.iterator.Iterator.take.trait_default,core.iter.traits.iterator.Iterator.take.default,bind_ok]
      choose! g run is using place_
      let big := f.rooms.entries.filter fun e => decide (n.val ≤ e.1.size.val)
      have sub : ∀ r ∈ (big.map Prod.fst).take 64, r ∈ rooms f := fun r hr => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
        exact List.mem_map_of_mem (List.mem_filter.mp hy).1
      obtain ⟨j,found⟩ := search_exact (core.iter.traits.iterator.IteratorTake
          (alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT Room))
        FreeRooms.take.closure.Insts.CoreOpsFunctionFnMutTupleShared1RoomOptionPairRoomPairU64Room (n,a)
        (fun r => (g r).map fun t => (r,t)) (OwnRooms.first_few big 64#usize) (by
          intro r hr
          refine (Straight.pass (run r (sub r hr)) _).trans ?_
          cases g r with
          | none => exact Straight.pass (x := none) rfl _
          | some t => exact (Straight.pass (x := some (r,t)) ((Straight.pass (x := (r,t)) rfl _).trans rfl) _))
      have same : scan (request (n,a)) (bucket f).rooms =
          (((big.map Prod.fst).take 64).findSome? fun r => (g r).map fun t => (r,t)).map fun b => cut b.1 b.2 := by
        have few_ : candidates (request (n,a)) (bucket f).rooms = ((big.map Prod.fst).take 64).map room := by
          simp only [candidates,bucket,rooms,List.filter_map,List.map_take,Mir.limit,big]
          rfl
        rw [scan,few_,List.findSome?_map]
        generalize (big.map Prod.fst).take 64 = xs at sub
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          have at_ := is x (sub x (by simp))
          have ih := ih fun r hr => sub r (by simp [hr])
          simp only [List.findSome?,Function.comp,← at_]
          cases g x with
          | none => simpa using ih
          | some t => rfl
      rw [← all,same]
      have found : core.iter.traits.iterator.Iterator.find_map.default _ _ _ _ = _ := found
      rw [found,bind_ok]
      cases hit : ((big.map Prod.fst).take 64).findSome? fun r => (g r).map fun t => (r,t) with
      | none =>
        simp only [show (64#usize).val = 64 from rfl,hit]
        exact Gives.ret ⟨rfl,by simp [bucket,rooms]⟩
      | some b =>
        obtain ⟨r,p,tail⟩ := b
        simp only [show (64#usize).val = 64 from rfl,hit]
        refine Gives.step fun ⟨_,m⟩ ran => ?_
        obtain ⟨sorted,short,is⟩ := remove_exact tidy.sorted ran
        have old : r ∈ rooms f := by
          obtain ⟨x,hx,eq⟩ := List.exists_of_findSome?_eq_some hit
          cases h : g x with
          | none => simp [h] at eq
          | some t =>
            simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
            exact eq.1 ▸ sub x hx
        have short := short old
        refine (finish sorted (by omega) p tail).imp ?_
        rintro ⟨x,f'⟩ ⟨at_,after⟩
        refine ⟨by rw [show x = _ from at_]; rfl,?_⟩
        rw [show bucket f' = _ from after,is]
        rfl

/-! ## The places of an object, by kind -/

def buckets (own : Own) : List Bucket := own.val.map bucket

def Fine (own : Own) : Prop := ∀ f ∈ own.val, Tidy f ∧ (rooms f).length ≤ Std.Usize.max

/-- Room for the kind is made if no place had it yet. A place that ends above the last address is none. -/
def putBack (kind : Nat) (r : Mir.Room) (bs : List Bucket) : List Bucket :=
  if r.start + r.size < Mir.bound then (bs ++ List.replicate (kind + 1 - bs.length) (Bucket.mk [] none)).modify kind (give · r) else bs

/-- The kinds are asked in turn until one has a place. -/
def ask (q : Mir.Request) : List Nat → List Bucket → Option Nat × List Bucket
  | [], bs => (none,bs)
  | kind :: kinds, bs =>
    match bs[kind]? with
    | none => ask q kinds bs
    | some b =>
      match take b q with
      | (some s,b') => (some s.base,bs.set kind b')
      | (none,b') => ask q kinds (bs.set kind b')

/-- **A section asks its kinds in turn**, and takes the place that the first with room for it chooses. -/
theorem asked_in_turn {own : Own} (fine : Fine own) (kinds : Slice Std.Usize) (size align : Std.U64) :
    Gives (own.take kinds size align) fun r =>
      (r.1.map (·.val),buckets r.2) = ask ⟨size.val,max align.val 1⟩ (kinds.val.map (·.val)) (buckets own) := by
  unfold Own.take
  refine Gives.step fun o nonzero => Gives.step fun a one => ?_
  have a_ : a.inner.val.val = max align.val 1 := by
    simp only [core.num.nonzero.NonZero.new,ok.injEq] at nonzero
    simp only [lift,ok.injEq] at one
    rw [← one,← nonzero]
    by_cases zero : align.val = 0
    · simp [zero,core.num.nonzero.NonZeroU64.MIN]
    · simp [zero]; omega
  rw [← a_]
  show Gives (do let iter ← ok (⟨kinds,0⟩ : core.slice.iter.Iter Std.Usize); Own.take_loop iter own size a) _
  simp only [bind_ok]
  unfold Own.take_loop
  let left (it : core.slice.iter.Iter Std.Usize) : List Nat := (it.slice.val.drop it.i).map (·.val)
  refine Gives.loops (fun x : core.slice.iter.Iter Std.Usize × Own => Fine x.2 ∧
    ask (request (size,a)) (left x.1) (buckets x.2) = ask (request (size,a)) (kinds.val.map (·.val)) (buckets own)) ?_ (And.intro fine rfl)
  rintro ⟨it,now⟩ ⟨fine,same⟩
  dsimp only at fine same ⊢
  unfold Own.take_loop.body
  by_cases more : it.i < it.slice.val.length
  · have rest : left it = (it.slice.val[it.i]).val :: left ⟨it.slice,it.i+1⟩ := by
      simp only [left]; rw [List.drop_eq_getElem_cons more]; rfl
    have next : core.slice.iter.IteratorSliceIter.next it = ok (some it.slice.val[it.i],⟨it.slice,it.i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]; rfl
    rw [next,bind_ok]
    generalize it.slice.val[it.i] = kind at rest
    rw [rest,ask] at same
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,Settled.mutable]
    show Gives (match now.slice.val[kind.val]? with
      | none => ok (ControlFlow.cont (_,(⟨now.slice.set_opt kind none⟩ : alloc.vec.Vec FreeRooms)))
      | some rooms_ => do
        let (o,rooms') ← rooms_.take size a
        match o with
        | none => ok (ControlFlow.cont (_,(⟨now.slice.set_opt kind (some rooms')⟩ : alloc.vec.Vec FreeRooms)))
        | some _ => ok (ControlFlow.done (o,(⟨now.slice.set_opt kind (some rooms')⟩ : alloc.vec.Vec FreeRooms)))) _
    have get : (buckets now)[kind.val]? = (now.slice.val[kind.val]?).map bucket := List.getElem?_map
    rw [get] at same
    cases at_ : now.slice.val[kind.val]? with
    | none =>
      have back : (⟨now.slice.set_opt kind none⟩ : alloc.vec.Vec FreeRooms) = now :=
        congrArg alloc.vec.Vec.mk (Slice.ext _ _ (by simp [Slice.set_opt,Settled.put_none]))
      rw [back]
      rw [at_] at same
      exact Gives.ret ⟨fine,same⟩
    | some f =>
      rw [at_] at same
      simp only [Option.map_some] at same
      obtain ⟨tidy,few⟩ := fine f (List.mem_of_getElem? at_)
      refine Gives.step fun ⟨o,f'⟩ ran => ?_
      obtain ⟨o₁,f₁,run,tidy',less,_⟩ := OwnRooms.taken tidy size a few
      obtain ⟨rfl,rfl⟩ : o₁ = o ∧ f₁ = f' := by rw [run] at ran; simpa using ran
      obtain ⟨first,second⟩ := take_exact tidy size a few _ ran
      dsimp only at first second
      have back : (⟨now.slice.set_opt kind (some f₁)⟩ : alloc.vec.Vec FreeRooms).val = now.val.set kind.val f₁ := by
        show (now.slice.set_opt kind (some f₁)).val = now.slice.val.set kind.val f₁
        simp [Slice.set_opt,Settled.put_some]
      have kept : buckets ⟨now.slice.set_opt kind (some f₁)⟩ = (buckets now).set kind.val (bucket f₁) := by
        rw [buckets,back,List.map_set]; rfl
      have fine' : Fine ⟨now.slice.set_opt kind (some f₁)⟩ := by
        intro g mem
        rw [back] at mem
        rcases List.mem_or_eq_of_mem_set mem with m | rfl
        · exact fine g m
        · exact ⟨tidy',by omega⟩
      cases chose : take (bucket f) (request (size,a)) with
      | mk hit b' =>
        rw [chose] at first second same
        dsimp only at first second same
        cases o₁ with
        | none =>
          cases hit with
          | some s => simp at first
          | none => exact Gives.ret ⟨fine',by rw [kept,second]; exact same⟩
        | some p =>
          cases hit with
          | none => simp at first
          | some s =>
            refine Gives.ret ?_
            rw [← same]
            simp only [Option.map_some,Option.some.injEq] at first ⊢
            rw [kept,second,first]
            exact same
  · have next : core.slice.iter.IteratorSliceIter.next it = ok (none,it) := by simp [core.slice.iter.IteratorSliceIter.next,more]
    rw [next,bind_ok]
    refine Gives.ret ?_
    have : left it = [] := by simp only [left]; rw [List.drop_eq_nil_of_le (by omega)]; rfl
    rw [this] at same
    exact same

/-- **An old place of a kind** joins the places of that kind and no other. -/
theorem put_back {own : Own} (fine : Fine own) (kind : Std.Usize) (start size : Std.U64) (known : kind.val < Std.Usize.max)
    (few : ∀ f ∈ own.val, (rooms f).length < Std.Usize.max) :
    Gives (own.give kind start size) fun own' => buckets own' = putBack kind.val ⟨size.val,start.val⟩ (buckets own) := by
  unfold Own.give
  refine Gives.step fun o made => ?_
  obtain ⟨_,run,is⟩ := returns (create start size)
  rw [made] at run
  obtain rfl : o = _ := by simpa using run
  cases o with
  | none =>
    refine Gives.ret ?_
    rw [putBack,ite_eq_right]
    intro fits
    simp [fits] at is
  | some r =>
    have fits : start.val + size.val < Mir.bound := by
      by_contra no
      simp [no] at is
    simp only [ite_eq_left fits,Option.map_some,Option.some.injEq] at is
    rw [putBack,ite_eq_left (show (⟨size.val,start.val⟩ : Mir.Room).start + _ < _ from fits),← is]
    refine Gives.step fun v ran => ?_
    have v_ : v.val = own.val ++ List.replicate (kind.val + 1 - own.val.length) ⟨⟨[],false⟩,none⟩ := by
      split at ran
      · rename_i short
        obtain ⟨i,add,ran⟩ := PartialLoop.bound ran
        have i_ : i.val = kind.val + 1 := by
          obtain ⟨j,run,_,is⟩ := Straight.plusSize kind 1#usize (by simp; omega)
          obtain rfl : j = i := by simpa [OverflowMode.addSize run,lift] using add
          simpa using is
        have none_ : P.Insts.CoreOpsFunctionFnMutTupleFreeRooms.call_mut FreeRooms.Insts.CoreDefaultDefault.default () =
            ok (⟨⟨[],false⟩,none⟩,FreeRooms.Insts.CoreDefaultDefault.default) := by
          have set_ : alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default Room = ok ⟨[],false⟩ := rfl
          have miss_ : core.option.Option.Insts.CoreDefaultDefault.default (Std.U64 × Alignment) = ok none := rfl
          have made : FreeRooms.Insts.CoreDefaultDefault.default = ok ⟨⟨[],false⟩,none⟩ := by
            unfold FreeRooms.Insts.CoreDefaultDefault.default
            exact (Straight.pass set_ _).trans ((Straight.pass miss_ _).trans rfl)
          exact (Straight.pass made _).trans rfl
        obtain ⟨w,run,is,_⟩ := returns (alloc.vec.Vec.resize_with.constant P.Insts.CoreOpsFunctionFnMutTupleFreeRooms own i
          FreeRooms.Insts.CoreDefaultDefault.default ⟨⟨[],false⟩,none⟩ none_)
        obtain rfl : w = v := by rw [run] at ran; simpa using ran
        rw [is,i_,List.take_of_length_le (by scalar_tac)]
      · rename_i long
        obtain rfl : own = v := by simpa using ran
        rw [show kind.val + 1 - own.val.length = 0 by scalar_tac]
        simp
    refine Gives.step fun ⟨f,back⟩ ran => ?_
    obtain ⟨at_,set⟩ := PartialLoop.got_mut _ ran
    dsimp only at at_ set
    have good : Tidy f ∧ (rooms f).length < Std.Usize.max := by
      have mem := List.mem_of_getElem? at_
      rw [v_] at mem
      rcases List.mem_append.mp mem with m | m
      · exact ⟨(fine f m).1,few f m⟩
      · rw [(List.mem_replicate.mp m).2]
        exact ⟨⟨.nil,fun _ => rfl,by simp [rooms],by simp [rooms]⟩,by simp [rooms]; scalar_tac⟩
    refine Gives.step fun f' ran => Gives.ret ?_
    have is' := give_exact good.1 r (by simp only [room,Mir.Room.mk.injEq] at is; rw [is.1,is.2]; exact fits) good.2 _ ran
    have pad : buckets own ++ List.replicate (kind.val + 1 - (buckets own).length) ⟨[],none⟩ = v.val.map bucket := by
      rw [v_,List.map_append,List.map_replicate]
      simp [buckets,bucket,rooms]
    rw [pad,buckets,show (back f').val = _ from set f',List.map_set,is']
    rw [List.modify_eq_set_getElem?]
    simp [List.getElem?_map,at_]

/-- **Where a section goes that does not stay**: to the old place that its kinds choose, or else to the unused end of the
segment. One without bytes asks no kind. -/
theorem settle_exact {own : Own} (fine : Fine own) (kinds : Slice Std.Usize) (size align : Std.U64) (end_ : cursor.Cursor)
    (valid : end_.next ≤ end_.end) (taken : Taken) :
    Gives (own.settle kinds (size,align) end_ taken) fun r =>
      let asked := if size.val = 0 then (none,buckets own) else ask ⟨size.val,max align.val 1⟩ (kinds.val.map (·.val)) (buckets own)
      buckets r.2.1 = asked.2 ∧ (match r.1 with | .Ok p => some p.val | .Err _ => none, project r.2.2.1) =
        match asked.1 with
        | some p => (some p,project end_)
        | none => Mir.append (project end_) ⟨size.val,align.val⟩ := by
  unfold Own.settle
  show Gives (if (size != 0#u64) = true then _ else _) _
  split
  · rename_i some_
    refine Gives.step fun ⟨o,own'⟩ ran => ?_
    have is := asked_in_turn fine kinds size align _ ran
    simp only at is ⊢
    rw [ite_eq_right (by scalar_tac),← is]
    cases o with
    | none =>
      refine Gives.step fun ⟨r,end'⟩ ran => Gives.ret ⟨rfl,?_⟩
      obtain ⟨_,run,post⟩ := returns (append end_ size align valid)
      rw [ran] at run
      obtain rfl := (by simpa using run : (r,end') = _)
      exact post
    | some p => exact Gives.step fun taken' _ => Gives.ret ⟨rfl,rfl⟩
  · rename_i none_
    simp only
    rw [ite_eq_left (by scalar_tac)]
    refine Gives.step fun ⟨r,end'⟩ ran => Gives.ret ⟨rfl,?_⟩
    obtain ⟨_,run,post⟩ := returns (append end_ size align valid)
    rw [ran] at run
    obtain rfl := (by simpa using run : (r,end') = _)
    exact post

#print axioms give_exact
#print axioms take_exact
#print axioms asked_in_turn
#print axioms put_back
#print axioms settle_exact
end RoomChoice

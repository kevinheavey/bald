import DynUnified
import DynAlloc

/-! Couple the mixed loader to the heap of dynamic TLS allocations.
Slots invisible after unload still own their original malloc ranges.
A thread releases them at catch-up or exit, before any replacement. -/
namespace Relr.Dynamic.Unified.Backed

open Dtv Alloc
variable {W : Type} {a b : Alloc.Heap} {w u : World}

abbrev Coordinates := Nat × Nat × Nat

def layout (w : World) (tp id : Nat) : Option Coordinates :=
  (w.slot tp id).map (fun x => (x.generation,x.base,x.data.length))

def Tracks (w : World) (h : Heap) :=
  ∀ t i g p n, layout w t i = some (g,p,n) ↔
    ∃ c ∈ h, c.owner = (t,i,g) ∧ c.value = p ∧ c.size = n

private def keep (w : World) (k : Key) : Bool :=
  (layout w k.1 k.2.1).any fun v => v.1 == k.2.2

private def clean (w : World) : Heap → Heap → Option Heap
  | [], h => some h
  | x::xs, h => do
    let next ← if keep w x.owner then some h else Alloc.release h x.owner x.raw
    clean w xs next

private theorem cleaned {xs : Heap} (ha : Alloc.Reachable a) (ok : clean w xs a = some b) :
    Alloc.Reachable b ∧ ∀ c, c ∈ b ↔ c ∈ a ∧
      (∀ x ∈ xs, x.owner = c.owner → keep w c.owner) := by
  induction xs generalizing a with
  | nil => cases ok; simp [ha]
  | cons x xs ih =>
    rw [clean] at ok
    cases hk : keep w x.owner with
    | true =>
      simp [hk] at ok
      obtain ⟨hb,mem⟩ := ih ha ok
      refine ⟨hb,fun c => ?_⟩
      simp [mem]
      intro _ _ eq; rw [← eq,hk]
    | false =>
      cases hr : Alloc.release a x.owner x.raw with
      | none => simp [hk,hr] at ok
      | some h =>
        simp [hk,hr] at ok
        obtain ⟨hb,mem⟩ := ih (.free ha hr) ok
        refine ⟨hb,fun c => ?_⟩
        by_cases same : c.owner = x.owner
        · simp [mem,(returned hr).2,same,hk]
        · simp [mem,(returned hr).2,same,Ne.symm same,and_assoc]

private theorem shrink (ha : Alloc.Reachable a) (h : Tracks w a)
    (sub : ∀ t i y, layout u t i = some y → layout w t i = some y)
    (ok : clean u a a = some b) : Alloc.Reachable b ∧ Tracks u b := by
  obtain ⟨hb,mem⟩ := cleaned ha ok
  refine ⟨hb,fun t i g p n => ⟨fun hu => ?_,?_⟩⟩
  · obtain ⟨c,hc,owner,val,len⟩ := (h t i g p n).mp (sub _ _ _ hu)
    exact ⟨c,(mem c).mpr ⟨hc,fun _ _ _ => by simp [keep,owner,hu]⟩,owner,val,len⟩
  · rintro ⟨c,hc,owner,val,len⟩
    obtain ⟨old,all⟩ := (mem c).mp hc
    have original := (h t i g p n).mpr ⟨c,old,owner,val,len⟩
    have yes := all c old rfl
    cases e : layout u t i with
    | none => simp [keep,owner,e] at yes
    | some y => rw [sub _ _ _ e] at original; exact original

private theorem refreshed (w : World) (tp t i : Nat) (y : Coordinates)
    (found : layout (refresh w tp) t i = some y) : layout w t i = some y := by
  by_cases eq : t = tp
  · simp [layout,refresh,eq] at found
    obtain ⟨x,hx,rfl⟩ := found
    simp [layout,eq,present hx]
  · simpa [layout,refresh,eq] using found

private theorem fresh {t i g p n : Nat} {data : List Nat} {c : Chunk}
    (h : Tracks w a) (vacant : w.slot t i = none)
    (owner : c.owner = (t,i,g)) (val : c.value = p) (len : c.size = n) (size : data.length = n) :
    Tracks (put w t i ⟨g,p,data⟩) (c::a) := by
  intro s j f q m
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← h s j f q m,owner,Prod.mk.injEq,val,len]
  by_cases eq : s = t ∧ j = i
  · obtain ⟨rfl,rfl⟩ := eq
    simp [layout,put,vacant,size]
  · have disj : ¬(t = s ∧ i = j) := fun k => eq ⟨k.1.symm,k.2.symm⟩
    simp [layout,put,eq,disj]
    intro left right; exact False.elim (disj ⟨left,right⟩)

/-- The allocator supplies raw addresses on misses. A hit ignores this input. -/
def demand (w : World) (a : Heap) (p : RuntimePlan) (e : RuntimePlan.Demand) (raw : Nat) :
    Option Heap := do
  let h ← clean (refresh w e.tp) a a
  match visible w e.tp p.modid with
  | some _ => return h
  | none =>
    let m ← w.live p.modid
    let key := (e.tp,p.modid,p.generation)
    let c ← entry key m.align m.data.length raw
    if c.value = e.base then alloc h key m.align m.data.length raw else none

variable {p : RuntimePlan} {e : RuntimePlan.Demand} {raw : Nat}

private theorem allocated {k : Key} {m : Dtv.Image} {c : Chunk}
    (got : entry k m.align m.data.length raw = some c)
    (next : alloc a k m.align m.data.length raw = some b) :
    b = c::a ∧ c.owner = k ∧ c.alignment = m.align ∧ c.size = m.data.length ∧
      c.raw = raw ∧ 0 < m.align := by
  unfold alloc at next
  simp only [got,Option.bind_eq_bind,Option.some_bind] at next
  split at next
  · rename_i ok
    obtain ⟨ha,wa,wn,align,fit,_⟩ := ok
    obtain ⟨owner,al,len,r,_⟩ := placement ha wa wn align got fit
    exact ⟨(Option.some.inj next).symm,owner,al,len,r,ha⟩
  · contradiction

def Supplied (w : World) (p : RuntimePlan) (e : RuntimePlan.Demand) (raw : Nat) (b : Heap) :=
  ∃ m c, w.live p.modid = some m ∧ p.generation = m.generation ∧ p.offset < m.data.length ∧
    c ∈ b ∧ c.owner = (e.tp,p.modid,m.generation) ∧ c.alignment = m.align ∧
    0 < m.align ∧ c.size = m.data.length ∧ c.value = e.base ∧ c.raw = raw

theorem service (ha : Alloc.Reachable a) (tracks : Tracks w a)
    (acc : access w e.tp p.modid p.generation p.offset e.base = some u)
    (ok : demand w a p e raw = some b) :
    Alloc.Reachable b ∧ Tracks u b ∧
      (visible w e.tp p.modid = none → Supplied w p e raw b) := by
  unfold demand at ok
  cases hr : clean (refresh w e.tp) a a with
  | none => simp [hr] at ok
  | some h =>
    have pair := shrink ha tracks (refreshed _ _) hr
    unfold access at acc
    split at acc
    · contradiction
    rename_i m live
    split at acc
    · rename_i bounds
      split at acc
      · rename_i cell found
        simp [hr,found] at ok
        cases acc; subst b; exact ⟨pair.1,pair.2,by simp [found]⟩
      · rename_i miss
        split at acc
        · cases acc
          cases got : entry (e.tp,p.modid,p.generation) m.align m.data.length raw with
          | none => simp [hr,miss,live,got] at ok
          | some c =>
            by_cases val : c.value = e.base
            · simp [hr,miss,live,got,val] at ok
              obtain ⟨rfl,owner,al,len,r,pos⟩ := allocated (m := m) got ok
              exact ⟨.add pair.1 ok,
                fresh pair.2 (by simp [refresh,miss]) owner val len rfl,
                fun _ => ⟨m,c,live,bounds.1,bounds.2,by simp,by rw [owner,bounds.1],al,pos,len,val,r⟩⟩
            · simp [hr,miss,live,got,val] at ok
        · contradiction
    · contradiction

structure State (W : Type) extends Process W where
  heap : Heap := []

def start (W : Type) : State W := ⟨Unified.start W,[]⟩

/-- Each reserved range supplies its own bytes. For the TLS heap this is
the entire raw allocation, including padding on both sides of the value. -/
structure Region where
  base : Nat
  size : Nat
  view : Store.File

def Region.apart (r s : Region) :=
  r.base+r.size ≤ s.base ∨ s.base+s.size ≤ r.base

instance (r s : Region) : Decidable (r.apart s) := by unfold Region.apart; infer_instance

def span (f : Frame W) (x : Runtime.Cell) : Region :=
  ⟨x.site,x.size,fun p => f.machine.slot.mem p⟩

def chunk (w : World) (d : Chunk) : Region :=
  ⟨d.raw,d.capacity,fun p =>
    match w.slot d.owner.1 d.owner.2.1 with
    | none => 0
    | some x => Store.applyWrite (fun _ => 0) ⟨d.value,x.data⟩ p⟩

def regions (z : State W) : List Region :=
  (z.space.keys.bind fun i => match z.space.mapping i with
    | none => []
    | some f => f.pkg.cells.map (span f)) ++ z.heap.map (chunk z.space.dtv)

def separated (z : State W) :=
  decide ((regions z).Pairwise Region.apart) &&
    (regions z).all fun r => decide (r.base+r.size ≤ 2^64)

def contains (p : Nat) (r : Region) := decide (r.base ≤ p ∧ p < r.base+r.size)

def memory (z : State W) : Store.File := fun p =>
  match (regions z).find? (contains p) with
  | none => 0
  | some r => r.view p

def update (w : World) (a : Heap) (raw : Nat) : Op W → Option Heap
  | .demand p e => demand w a p e raw
  | .exit tp => clean (exitThread w tp) a a
  | _ => some a

def step (c : Lifetime.Catalog) (z : State W) (o : Op W × Nat) : Option (State W) := do
  let t ← Unified.step c z.toProcess o.1
  let h ← update z.space.dtv z.heap o.2 o.1
  if separated ⟨t,h⟩ then some ⟨t,h⟩ else none

def run (c : Lifetime.Catalog) : State W → List (Op W × Nat) → Option (State W)
  | z,[] => some z
  | z,x::xs => (step c z x).bind (fun u => run c u xs)

structure Invariant (c : Lifetime.Catalog) (z : State W) : Prop where
  loader : Ready c z.toProcess
  heap : Alloc.Reachable z.heap
  tracks : Tracks z.space.dtv z.heap
  reserved : separated z

variable {c : Lifetime.Catalog} {z t : State W} {o : Op W × Nat} {xs : List (Op W × Nat)}

theorem project (ok : step c z o = some t) :
    Unified.step c z.toProcess o.1 = some t.toProcess ∧
    update z.space.dtv z.heap o.2 o.1 = some t.heap ∧ separated t := by
  cases first : Unified.step c z.toProcess o.1 with
  | none => simp [step,first] at ok
  | some next =>
    cases second : update z.space.dtv z.heap o.2 o.1 with
    | none => simp [step,first,second] at ok
    | some h =>
      cases test : separated (State.mk next h) with
      | false => simp [step,first,second,test] at ok
      | true => simp [step,first,second,test] at ok; cases ok; exact ⟨rfl,rfl,test⟩

private theorem collect_slots {ks : List Nat} {l : Lifetime.State} {s v : Space W}
    (ok : collect c l ks s = some v) : v.dtv.slot = s.dtv.slot := by
  induction ks generalizing s with
  | nil => cases ok; rfl
  | cons k ks ih =>
    rw [collect] at ok
    repeat' first | split at ok | contradiction
    all_goals exact (ih ok).trans rfl

private theorem write_layout {tp i : Nat} {data : List Nat}
    (ok : replace w tp i data = some u) : layout u = layout w := by
  unfold replace at ok
  split at ok
  · contradiction
  rename_i x hx
  split at ok
  · rename_i len
    cases ok
    funext s j
    by_cases eq : s = tp ∧ j = i
    · simp [layout,put,eq,present hx,len]
    · simp [layout,put,eq]
  · contradiction

private theorem same {y v : Process W} {op : Op W}
    (ok : Unified.step c y op = some v) (noDemand : ∀ p e, op ≠ .demand p e)
    (noExit : ∀ t, op ≠ .exit t) : layout v.space.dtv = layout y.space.dtv := by
  suffices v.space.dtv.slot = y.space.dtv.slot ∨ layout v.space.dtv = layout y.space.dtv by
    rcases this with h|h
    · unfold layout; rw [h]
    · exact h
  cases op with
  | exit tp => exact absurd rfl (noExit tp)
  | demand p e => exact absurd rfl (noDemand p e)
  | control cmd =>
    have hs := (Unified.control ok).2.1
    unfold settle at hs
    split at hs
    · exact .inl (collect_slots hs)
    · rw [← Option.some.inj hs]; exact .inl rfl
  | write id gen tp bytes =>
    cases h : y.space.find id gen with
    | none => simp [Unified.step,h] at ok
    | some a =>
      cases hw : replace y.space.dtv tp id bytes with
      | none => simp [Unified.step,h,hw] at ok
      | some w =>
        simp [Unified.step,h,hw] at ok; cases ok
        exact .inr (write_layout hw)
  | mount id data =>
    cases h : Lifetime.retained c y.life.handles data.owner with
    | false => simp [Unified.step,h,guard] at ok; cases ok
    | true =>
      simp only [Unified.step,Space.mount,Dtv.load] at ok
      split at ok
      · simp [h,guard] at ok; cases ok; exact .inl rfl
      · simp [h,guard] at ok
  | fix id gen e =>
    cases h : y.space.find id gen with
    | none => simp [Unified.step,Space.fixup,h] at ok
    | some a =>
      cases hx : a.push e with
      | none => simp [Unified.step,Space.fixup,h,hx] at ok
      | some f => simp [Unified.step,Space.fixup,h,hx] at ok; cases ok; exact .inl rfl

private theorem requested {y v : Process W} (hs : Ready c y)
    (ok : Unified.step c y (.demand p e) = some v) :
    access y.space.dtv e.tp p.modid p.generation p.offset e.base = some v.space.dtv ∧
      e.tp < 2^64 := by
  cases h : y.space.address p e with
  | none => simp [Unified.step,h] at ok
  | some v' =>
    simp [Unified.step,h] at ok; cases ok
    refine ⟨(address hs.space h).2.2.2.1,?_⟩
    apply Nat.lt_of_not_ge; intro bad; have bad := Nat.not_lt.mpr bad
    cases hh : y.space.find p.modid p.generation <;> simp [Space.address,guard,bad,hh] at h
    cases h

theorem preserves (hz : Invariant c z) (ok : step c z o = some t) : Invariant c t := by
  obtain ⟨op,raw⟩ := o
  obtain ⟨first,second,checked⟩ := project ok
  simp only at first second
  have ready := (Unified.preserves hz.loader first).1
  cases op with
  | demand p e =>
    obtain ⟨r,h,_⟩ := service hz.heap hz.tracks (requested hz.loader first).1 second
    exact ⟨ready,r,h,checked⟩
  | exit tp =>
    have eq : exitThread z.space.dtv tp = t.space.dtv := by
      simp [Unified.step] at first
      exact congrArg (fun x : Process W => x.space.dtv) first
    obtain ⟨r,h⟩ := shrink hz.heap hz.tracks (u := exitThread z.space.dtv tp)
      (by
        intro s i y got
        by_cases hs : s = tp
        · simp [layout,exitThread,hs] at got
        · simpa [layout,exitThread,hs] using got) second
    rw [eq] at h
    exact ⟨ready,r,h,checked⟩
  | _ =>
    have eq := same first (by simp) (by simp)
    have keepHeap : z.heap = t.heap := Option.some.inj second
    refine ⟨ready,by rw [← keepHeap]; exact hz.heap,?_,checked⟩
    unfold Tracks
    rw [eq,← keepHeap]
    exact hz.tracks

/-- At the instant of a miss, an actual glibc placement has been checked
against every outstanding raw allocation, including stale DTV entries.
Both addressing conventions select the same newly initialized bytes. -/
theorem miss (hz : Invariant c z) (ok : step c z (.demand p e,raw) = some t)
    (cold : visible z.space.dtv e.tp p.modid = none) :
    ∃ m d x, z.space.dtv.live p.modid = some m ∧ d ∈ t.heap ∧
      d.raw = raw ∧ d.value = e.base ∧ d.alignment = m.align ∧ Alloc.Safe d ∧
      d.owner = (e.tp,p.modid,p.generation) ∧
      t.space.dtv.seen e.tp = z.space.dtv.epoch ∧ visible t.space.dtv e.tp p.modid = some x ∧
      x.data = m.data ∧ gd x p.offset = d.value+p.offset ∧ desc x e.tp p.offset = d.value+p.offset := by
  obtain ⟨first,second,_⟩ := project ok
  obtain ⟨acc,width⟩ := requested hz.loader first
  obtain ⟨reach,_,sup⟩ := service hz.heap hz.tracks acc second
  obtain ⟨m,d,live,gen,bd,h,owner,align,pos,len,val,r⟩ := sup cold
  obtain ⟨u,x,installed,_,seen,vis,data,g,desc,_⟩ :=
    Alloc.install reach live hz.loader.space.reachable cold width bd h owner align pos len
  rw [gen,← val,installed] at acc
  cases Option.some.inj acc
  exact ⟨m,d,x,live,h,r,val,align,(Alloc.isolation reach).1 _ h,
    by rw [gen,owner],seen,vis,data,g,desc⟩

theorem execution (hz : Invariant c z) (ok : run c z xs = some t) :
    Invariant c t ∧ Unified.run c z.toProcess (xs.map Prod.fst) = some t.toProcess := by
  induction xs generalizing z with
  | nil => cases ok; exact ⟨hz,rfl⟩
  | cons x xs ih =>
    cases h : step c z x with
    | none => simp [run,h] at ok
    | some y =>
      obtain ⟨inv,sub⟩ := ih (preserves hz h) (by simpa [run,h] using ok)
      exact ⟨inv,by simpa [Unified.run,(project h).1] using sub⟩

private theorem init (c : Lifetime.Catalog) (W : Type) : Invariant c (start W) :=
  ⟨(history (c := c) (xs := []) (z := Unified.start W) rfl).ready,.empty,
    by simp [Tracks,start,Unified.start,layout,empty],by simp [separated,regions,start,Unified.start]⟩

theorem history (ok : run c (start W) xs = some t) :
    Observed c (xs.map Prod.fst) t.toProcess ∧ Invariant c t ∧
    (∀ d ∈ t.heap, Alloc.Safe d) ∧ t.heap.Pairwise (fun x y => apart x y = true) := by
  obtain ⟨inv,sub⟩ := execution (init c W) ok
  exact ⟨Unified.history sub,inv,Alloc.isolation inv.heap⟩

private theorem apart_of_pairwise {x y : Chunk} (h : a.Pairwise (fun x y => apart x y = true))
    (hx : x ∈ a) (hy : y ∈ a) (ne : x ≠ y) : apart x y = true ∨ apart y x = true := by
  induction a with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hxs <;> rcases List.mem_cons.mp hy with rfl|hys
    · contradiction
    · exact .inl (head _ hys)
    · exact .inr (head _ hxs)
    · exact ih tail hxs hys

/-- All slot extents are separated, even when an unloaded module has stale
storage on one thread and a new incarnation with the same ID on another. -/
theorem disjoint (hz : Invariant c z) {s i u j : Nat} {x y : Cell}
    (hx : z.space.dtv.slot s i = some x) (hy : z.space.dtv.slot u j = some y)
    (ne : s ≠ u ∨ i ≠ j) :
    x.base+x.data.length ≤ y.base ∨ y.base+y.data.length ≤ x.base := by
  obtain ⟨a,ha,keyA,valA,lenA⟩ :=
    (hz.tracks s i x.generation x.base x.data.length).mp (by simp [layout,hx])
  obtain ⟨b,hb,keyB,valB,lenB⟩ :=
    (hz.tracks u j y.generation y.base y.data.length).mp (by simp [layout,hy])
  obtain ⟨safe,pairs⟩ := Alloc.isolation hz.heap
  have sep := apart_of_pairwise pairs ha hb (by
    intro eq
    rw [eq,keyB] at keyA
    simp only [Prod.mk.injEq] at keyA
    exact ne.elim (fun h => h keyA.1.symm) (fun h => h keyA.2.1.symm))
  have sa := safe _ ha
  have sb := safe _ hb
  simp only [apart,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at sep
  unfold Alloc.Safe at sa sb
  rcases sep with h|h <;> omega

/-- Both the mixed runtime observations and the heap ownership invariant
are available at any cut, including a suspended constructor or resolver. -/
theorem interleaving (ok : run c (start W) xs = some t) :
    ∀ pre o post, xs = pre ++ o :: post →
      ∃ a b, run c (start W) pre = some a ∧ step c a o = some b ∧ run c b post = some t ∧
        Invariant c a ∧ Invariant c b ∧ Effect c a.toProcess b.toProcess o.1 := by
  intro pre op post eq
  subst xs
  have use := (Unified.interleaving (execution (init c W) ok).2).2
    (pre.map Prod.fst) op.1 (post.map Prod.fst) (by simp)
  have cut (v : State W) (left : List (Op W × Nat)) :
      run c v (left ++ op::post) = (run c v left).bind (fun u => run c u (op::post)) := by
    induction left generalizing v with
    | nil => rfl
    | cons o os ih => rw [List.cons_append,run,run,Option.bind_assoc]; exact congrArg _ (funext ih)
  rw [cut] at ok
  cases before : run c (start W) pre with
  | none => simp [before] at ok
  | some a =>
    cases next : step c a op with
    | none => simp [before,run,next] at ok
    | some b =>
      obtain ⟨inv,h⟩ := execution (init c W) before
      obtain ⟨v,u,hv,hu,_,_,_,effect⟩ := use
      have ev := Option.some.inj (hv.symm.trans h)
      subst v
      have eu := Option.some.inj (hu.symm.trans (project next).1)
      subst u
      exact ⟨a,b,rfl,next,by simpa [before,run,next] using ok,inv,preserves inv next,effect⟩

private theorem unique {rs : List Region} {p : Nat} {r : Region}
    (sep : rs.Pairwise Region.apart) (hr : r ∈ rs) (inside : contains p r) :
    rs.find? (contains p) = some r := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hr with rfl | mem
    · exact List.find?_cons_of_pos _ inside
    · have apart := head r mem
      have no : ¬contains p s := by
        simp only [contains,decide_eq_true_eq] at inside ⊢
        unfold Region.apart at apart
        omega
      simp [List.find?_cons,no,ih tail mem]

theorem shared (hz : Invariant c z) {r : Region} (hr : r ∈ regions z)
    {base size : Nat} (bounds : r.base ≤ base ∧ base+size ≤ r.base+r.size) :
    base+size ≤ 2^64 ∧ Store.read (memory z) base size = Store.read r.view base size := by
  have checked := hz.reserved
  simp only [separated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  refine ⟨Nat.le_trans bounds.2 (checked.2 r hr),?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [Store.read_at,Store.read_at]
  simp only [Store.read_length] at hi
  have inside : contains (base+i) r := by unfold contains; exact decide_eq_true (by omega)
  rw [memory,unique checked.1 hr inside]

theorem cell_bytes (hz : Invariant c z) {i : Nat} {f : Frame W} (hf : z.space.mapping i = some f)
    {d : Runtime.Cell} (hd : d ∈ f.pkg.cells) :
    d.site+d.size ≤ 2^64 ∧
    Store.read (memory z) d.site d.size = Store.read f.machine.slot.mem d.site d.size := by
  have hr : span f d ∈ regions z := by
    apply List.mem_append_left
    apply List.mem_bind.mpr
    exact ⟨i,hz.loader.space.listed i f hf,by rw [hf]; exact List.mem_map.mpr ⟨d,hd,rfl⟩⟩
  exact shared hz hr (base := d.site) (size := d.size) ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem thread_bytes (hz : Invariant c z) {tp i : Nat} {x : Cell}
    (hx : z.space.dtv.slot tp i = some x) :
    x.base+x.data.length ≤ 2^64 ∧ Store.read (memory z) x.base x.data.length = x.data := by
  obtain ⟨d,hd,key,val,len⟩ :=
    (hz.tracks tp i x.generation x.base x.data.length).mp (by simp [layout,hx])
  have hr : chunk z.space.dtv d ∈ regions z :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,hd,rfl⟩)
  have fit := (Alloc.isolation hz.heap).1 d hd
  unfold Alloc.Safe at fit
  have bounds : (chunk z.space.dtv d).base ≤ x.base ∧
      x.base+x.data.length ≤ (chunk z.space.dtv d).base+(chunk z.space.dtv d).size := by
    simp only [chunk]; omega
  obtain ⟨bound,eq⟩ := shared hz hr bounds
  refine ⟨bound,eq.trans ?_⟩
  simp only [chunk,key,val,hx]
  exact Store.read_write (fun _ => 0) ⟨x.base,x.data⟩

theorem descriptor (hz : Invariant c z) {f : Frame W} (hf : z.space.mapping p.modid = some f)
    (h : f.covers p) : p.Published (memory z) := by
  have eq (a v : Nat) (hm : RuntimePlan.slot a v ∈ p.cells) :
      RuntimePlan.fetch (memory z) a = RuntimePlan.fetch f.machine.slot.mem a := by
    have e := (cell_bytes hz hf (h.2.2 hm)).2
    simp only [RuntimePlan.slot,Runtime.Cell.size,Runtime.width] at e
    exact congrArg value e
  unfold RuntimePlan.Published
  rw [eq p.site p.modid (by simp [RuntimePlan.cells]),
      eq _ p.offset (by simp [RuntimePlan.cells]), eq _ p.entry (by simp [RuntimePlan.cells]),
      eq _ p.arg (by simp [RuntimePlan.cells]), eq p.arg p.modid (by simp [RuntimePlan.cells]),
      eq _ p.offset (by simp [RuntimePlan.cells]),eq _ p.generation (by simp [RuntimePlan.cells])]
  exact f.published p h

/-- A demand follows the words in one process-wide memory. It resolves
to a byte in the correct thread's block in that same address space. -/
theorem shared_demand (hz : Invariant c z) (ok : step c z (.demand p e,raw) = some t) :
    p.Published (memory z) ∧ p.service (memory z) z.space.dtv e = some t.space.dtv ∧
    ∃ x, visible t.space.dtv e.tp p.modid = some x ∧ x.generation = p.generation ∧
      p.offset < x.data.length ∧ gd x p.offset = x.base+p.offset ∧
      desc x e.tp p.offset = x.base+p.offset ∧
      Store.read (memory t) x.base x.data.length = x.data ∧
      x.data[p.offset]? = some (memory t (x.base+p.offset)) := by
  have ht := preserves hz ok
  obtain ⟨first,_⟩ := project ok
  have step_addr : z.space.address p e = some t.space := by
    simp only [Unified.step] at first
    cases h : z.space.address p e with
    | none => simp [h] at first
    | some v => simp [h] at first; rw [← first]
  obtain ⟨_,_,⟨f,hf,covers,_⟩,acc,⟨x,hx,gen,bound,g,d⟩,_⟩ :=
    address hz.loader.space step_addr
  have pub := descriptor hz hf covers
  have read := (thread_bytes ht (present hx)).2
  refine ⟨pub,?_,x,hx,gen,bound,g,d,read,?_⟩
  · have live : z.space.dtv.live p.modid = some f.pkg.tls := by
      rw [hz.loader.space.paired,hf]; rfl
    obtain ⟨i,o,r,a,j,b,v⟩ := pub
    simpa [RuntimePlan.service,r,a,j,b,v,i,o,live,covers.1] using acc
  · have h := congrArg (fun data => data[p.offset]?) read
    simpa only [List.getElem?_eq_getElem (show p.offset <
      (Store.read (memory t) x.base x.data.length).length by simp [bound]),Store.read_at] using h.symm

/-- The last close invalidates the binding when callbacks have drained.
An unsynchronized thread still owns its stale storage, so a later allocation
cannot silently overlap it. -/
theorem retire (hz : Invariant c z) {cmd : Lifetime.Op} {f : Frame W} {i : Nat}
    (ok : step c z (.control cmd,raw) = some t) (done : t.life.pending = [])
    (hf : z.space.mapping i = some f) (lost : ¬ Lifetime.Held c t.life.handles f.pkg.owner) :
    t.space.mapping i = none ∧ t.heap = z.heap ∧ t.space.dtv.slot = z.space.dtv.slot ∧
      (∀ site tp, f.machine.phase site tp = .idle) ∧
      (∀ tp, visible t.space.dtv tp i = none) ∧
      (∀ tp x, z.space.dtv.slot tp i = some x → Store.read (memory t) x.base x.data.length = x.data) := by
  obtain ⟨u,h,_⟩ := project ok
  have settled := (Unified.control u).2.1
  obtain ⟨maps,dead⟩ := Unified.retired hz.loader.space done settled
  obtain ⟨idle,invalid⟩ := dead i f hf lost
  have sameSlots : t.space.dtv.slot = z.space.dtv.slot := by
    simp [settle,done] at settled
    exact collect_slots settled
  refine ⟨?_,(Option.some.inj h).symm,sameSlots,idle,fun tp => (invalid tp 0 0 0).1,?_⟩
  · cases found : t.space.mapping i with
    | none => rfl
    | some g =>
      obtain ⟨hg,held⟩ := (maps i g).mp found
      cases Option.some.inj (hf.symm.trans hg)
      exact False.elim (lost held)
  · intro tp x hx
    exact (thread_bytes (preserves hz ok) (tp := tp) (i := i) (by rw [sameSlots,hx])).2

/-- Modelled thread exit returns exactly the exiting thread's chunks,
including those left by previous unloads. -/
theorem exited (hz : Invariant c z) {tp : Nat} (ok : step c z (.exit tp,raw) = some t) :
    ∀ d, d ∈ t.heap ↔ d ∈ z.heap ∧ d.owner.1 ≠ tp := by
  obtain ⟨_,release,_⟩ := project ok
  have issued : clean (exitThread z.space.dtv tp) z.heap z.heap = some t.heap := release
  have mem := (cleaned hz.heap issued).2
  intro d
  rw [mem]
  constructor
  · rintro ⟨hd,all⟩
    refine ⟨hd,fun eq => ?_⟩
    have kept := all d hd rfl
    simp [keep,layout,exitThread,eq] at kept
  · rintro ⟨hd,ne⟩
    refine ⟨hd,fun _ _ _ => ?_⟩
    have h := (hz.tracks d.owner.1 d.owner.2.1 d.owner.2.2 d.value d.size).mpr
      ⟨d,hd,rfl,rfl,rfl⟩
    have eq : layout (exitThread z.space.dtv tp) d.owner.1 d.owner.2.1 =
        layout z.space.dtv d.owner.1 d.owner.2.1 := by simp [layout,exitThread,ne]
    simp [keep,eq,h]

end Relr.Dynamic.Unified.Backed

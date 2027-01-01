import ScanTies
import LoopRounds

/-! The queue of references in the order of GNU ld's scan: it gives back the
one with the earliest visit and sweep, and of those the first member and
position. Only the current visit is kept in order. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline bald_resolve_extract_waiting bald_resolve_extract_waiting.scan
open alloc.collections.btree.map
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace ScanQueue

abbrev Entries := List (Std.U128 × Std.Usize)

/-- What waits for later visits, if `f` gives each bucket's references. -/
def rows (f : Nat → List Std.U64) (es : Entries) : List (Nat × Nat) :=
  es.flatMap fun e => (f e.2.val).map fun t => (e.1.val,t.val)

def bucket (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (b : Nat) : List Std.U64 := (v.val[b]?.map (·.val)).getD []

/-- The references that wait, each as its visit and sweep and its member and position. -/
def waits (w : Waiting) : List (Nat × Nat) :=
  (ScanTies.all w.current).map (fun t => (w.priority.val,t.val)) ++ rows (bucket w.buckets) w.later.entries

structure Good (w : Waiting) : Prop where
  fine : ScanTies.Fine w.current
  ordered : Ordered (fun k : Std.U128 => k.val) w.later.entries
  ahead : ∀ e ∈ w.later.entries, w.priority.val < e.1.val
  inside : ∀ e ∈ w.later.entries, e.2.val < w.buckets.val.length
  apart : w.later.entries.Pairwise fun a b => a.2.val ≠ b.2.val
  used : ∀ e ∈ w.later.entries, bucket w.buckets e.2.val ≠ []
  last : ∀ p, w.last = some p → p ∈ w.later.entries

theorem law : Compares core.cmp.OrdU128 (fun k : Std.U128 => k.val) := fun _ _ => rfl

theorem rows_same {f g : Nat → List Std.U64} {es : Entries} (h : ∀ e ∈ es, g e.2.val = f e.2.val) : rows g es = rows f es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [rows,List.flatMap_cons] at ih ⊢
    rw [h e (by simp),ih fun a m => h a (by simp [m])]

/-- One more reference in the bucket of one visit. -/
theorem rows_add {f g : Nat → List Std.U64} {es : Entries} (apart : es.Pairwise fun a b => a.2.val ≠ b.2.val)
    {e : Std.U128 × Std.Usize} (mem : e ∈ es) {x : Std.U64} (here : g e.2.val = f e.2.val ++ [x])
    (others : ∀ b, b ≠ e.2.val → g b = f b) : (rows g es).Perm ((e.1.val,x.val) :: rows f es) := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨no,apart⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with eq | mem
    · subst eq
      have rest : rows g es = rows f es := rows_same fun a m => others _ (no a m).symm
      simp only [rows,List.flatMap_cons] at rest ⊢
      rw [rest,here,List.map_append,List.append_assoc]
      exact List.perm_middle
    · have := ih apart mem
      simp only [rows,List.flatMap_cons] at this ⊢
      rw [others a.2.val (no e mem)]
      exact (List.Perm.append_left _ this).trans List.perm_middle

theorem grow (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (i : Std.Usize) (x : Std.U64) (inside : i.val < v.val.length)
    (room : (bucket v i.val).length < Usize.max) :
    ∃ b back c, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U64)) v i = ok (b,back) ∧
      alloc.vec.Vec.push b x = ok c ∧ (back c).val.length = v.val.length ∧
      bucket (back c) i.val = bucket v i.val ++ [x] ∧ ∀ j, j ≠ i.val → bucket (back c) j = bucket v j := by
  obtain ⟨⟨b,back⟩,run,eb,ef⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i inside)
  have at_ : bucket v i.val = b.val := by
    unfold bucket; rw [List.getElem?_eq_getElem inside,eb]; rfl
  obtain ⟨c,push,ec⟩ := Straight.result (alloc.vec.Vec.push_spec b x (at_ ▸ room))
  refine ⟨b,back,c,by rw [alloc.vec.Vec.index_mut_slice_index]; exact run,push,?_⟩
  rw [ef]
  refine ⟨by simp,?_,fun j ne => ?_⟩
  · rw [at_,← ec]; unfold bucket; simp [inside]
  · unfold bucket; simp [ne.symm]

theorem arrive (t : Ties) (fine : ScanTies.Fine t) (x : Std.U64) :
    ∃ g, alloc.collections.binary_heap.BinaryHeap.push (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) t.arrived x = ok g ∧
      ScanTies.Fine { t with arrived := g } ∧ (ScanTies.all { t with arrived := g }).Perm (x :: ScanTies.all t) := by
  obtain ⟨g,run,up,perm⟩ := ScanTies.push_exact t.arrived x
  exact ⟨g,run,⟨fine.waited,up⟩,(List.Perm.append_left _ perm).trans List.perm_middle⟩

theorem rows_length {f : Nat → List Std.U64} {es : Entries} (used : ∀ e ∈ es, f e.2.val ≠ []) : es.length ≤ (rows f es).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := ih fun a m => used a (by simp [m])
    have := List.length_pos_iff.mpr (used e (by simp))
    simp only [rows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at *
    omega

theorem rows_bucket {f : Nat → List Std.U64} {es : Entries} {e : Std.U128 × Std.Usize} (mem : e ∈ es) :
    (f e.2.val).length ≤ (rows f es).length := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    simp only [rows,List.flatMap_cons,List.length_append,List.length_map] at *
    rcases List.mem_cons.mp mem with eq | mem
    · subst eq; omega
    · have := ih mem; omega

/-- There is space for another bucket, or the call returned. -/
def Space (w : Waiting) (r : Result Waiting) : Prop := w.buckets.val.length < Usize.max ∨ ∃ u, r = ok u

theorem full {v : alloc.vec.Vec (alloc.vec.Vec Std.U64)} (h : ¬v.val.length < Usize.max) (x : alloc.vec.Vec Std.U64) :
    alloc.vec.Vec.push v x = fail .maximumSizeExceeded := by
  have : ¬v.val.length + 1 ≤ Std.U32.max := by scalar_tac
  have : ¬v.val.length + 1 ≤ Usize.max := by omega
  unfold alloc.vec.Vec.push
  simp [*]

/-- What `push` promises, for a reference with this key and tie. -/
def Pushed (w : Waiting) (k : Std.U128) (t : Std.U64) (r : Result Waiting) : Prop :=
  ∃ u, r = ok u ∧ Good u ∧ (waits u).Perm ((k.val,t.val) :: waits w) ∧ u.buckets.val.length ≤ w.buckets.val.length + 1

theorem to_current (w : Waiting) (good : Good w) (t : Std.U64) :
    Pushed w w.priority t (do
      let g ← alloc.collections.binary_heap.BinaryHeap.push (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) w.current.arrived t
      ok { w with current := { w.current with arrived := g } }) := by
  obtain ⟨g,run,fine,perm⟩ := arrive w.current good.fine t
  refine ⟨{ w with current := { w.current with arrived := g } },by rw [run]; exact bind_ok _ _,{ good with fine := fine },?_,Nat.le_succ _⟩
  exact List.Perm.append_right _ (perm.map _)

theorem to_bucket (w : Waiting) (good : Good w) (t : Std.U64) (e : Std.U128 × Std.Usize) (mem : e ∈ w.later.entries)
    (room : (waits w).length < Usize.max) :
    ∃ b back c, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U64)) w.buckets e.2 = ok (b,back) ∧
      alloc.vec.Vec.push b t = ok c ∧ ∀ later last, later.entries = w.later.entries → (∀ p, last = some p → p ∈ later.entries) →
        Good { w with later := later, buckets := back c, last := last } ∧
        (waits { w with later := later, buckets := back c, last := last }).Perm ((e.1.val,t.val) :: waits w) ∧
        (back c).val.length = w.buckets.val.length := by
  have fits := rows_bucket (f := bucket w.buckets) mem
  unfold waits at room
  rw [List.length_append] at room
  obtain ⟨b,back,c,run,push,len,here,others⟩ := grow w.buckets e.2 t (good.inside e mem) (by omega)
  refine ⟨b,back,c,run,push,fun later last same mem' => ⟨⟨good.fine,?_,?_,?_,?_,?_,mem'⟩,?_,len⟩⟩
  · exact same ▸ good.ordered
  · exact same ▸ good.ahead
  · dsimp only; rw [same,len]; exact good.inside
  · exact same ▸ good.apart
  · dsimp only; rw [same]
    intro a m
    by_cases eq : a.2.val = e.2.val
    · rw [eq,here]; simp
    · rw [others _ eq]; exact good.used a m
  · unfold waits; dsimp only; rw [same]
    exact (List.Perm.append_left _ (rows_add good.apart mem here others)).trans List.perm_middle

/-- A new bucket for a visit that has none. -/
theorem placed (w : Waiting) (good : Good w) {k p : Std.U128} {n : Std.Usize} (size : n.val = w.buckets.val.length)
    {l r : Entries} (join : w.later.entries = l ++ r) (ordered : Ordered (fun k : Std.U128 => k.val) (l ++ (k,n) :: r))
    {v : alloc.vec.Vec (alloc.vec.Vec Std.U64)} (len : v.val.length = w.buckets.val.length + 1) {xs : List Std.U64} (some_ : xs ≠ [])
    (here : bucket v n.val = xs) (others : ∀ j, j ≠ n.val → bucket v j = bucket w.buckets j) {cur : Ties} (fine : ScanTies.Fine cur)
    (ahead : ∀ e ∈ l ++ (k,n) :: r, p.val < e.1.val) {later : BTreeMap Std.U128 Std.Usize alloc.alloc.Global}
    (is : later.entries = l ++ (k,n) :: r) {last : Option (Std.U128 × Std.Usize)} (known : ∀ p, last = some p → p ∈ later.entries) :
    Good ⟨p,cur,later,v,last⟩ ∧ (waits ⟨p,cur,later,v,last⟩).Perm
      ((ScanTies.all cur).map (fun t => (p.val,t.val)) ++ (xs.map (fun t => (k.val,t.val)) ++ rows (bucket w.buckets) w.later.entries)) := by
  have old (e) (m : e ∈ l ++ r) : e.2.val < n.val := size ▸ good.inside e (join ▸ m)
  have split_ (e) (m : e ∈ l ++ (k,n) :: r) : e = (k,n) ∨ e ∈ l ++ r := by
    simp only [List.mem_append,List.mem_cons] at m ⊢; tauto
  refine ⟨⟨fine,is ▸ ordered,is ▸ ahead,?_,?_,?_,known⟩,?_⟩
  · dsimp only; rw [is]; intro e m
    rcases split_ e m with eq | m
    · subst eq; dsimp only; omega
    · have := old e m; omega
  · dsimp only; rw [is]
    refine (List.perm_middle.pairwise_iff fun h => h.symm).mpr (List.pairwise_cons.mpr ⟨fun e m => ?_,join ▸ good.apart⟩)
    have := old e m; dsimp only; omega
  · dsimp only; rw [is]; intro e m
    rcases split_ e m with eq | m
    · subst eq; rw [here]; exact some_
    · rw [others _ (Nat.ne_of_lt (old e m))]; exact good.used e (join ▸ m)
  · unfold waits; dsimp only; rw [is]
    refine List.Perm.append_left _ ((List.Perm.flatMap_right _ List.perm_middle).trans ?_)
    rw [List.flatMap_cons]
    have same : rows (bucket v) (l ++ r) = rows (bucket w.buckets) w.later.entries := by
      rw [join]; exact rows_same fun e m => others _ (Nat.ne_of_lt (old e m))
    unfold rows at same ⊢
    dsimp only
    rw [same,here]

/-- The buckets with one more, which holds `x`. -/
theorem extended (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (x : alloc.vec.Vec Std.U64) (space : v.val.length < Usize.max) :
    ∃ u, alloc.vec.Vec.push v x = ok u ∧ u.val.length = v.val.length + 1 ∧ bucket u v.val.length = x.val ∧
      ∀ j, j ≠ v.val.length → bucket u j = bucket v j := by
  obtain ⟨u,run,eu⟩ := Straight.result (alloc.vec.Vec.push_spec v x space)
  refine ⟨u,run,by simp [eu],by simp [bucket,eu],fun j ne => ?_⟩
  unfold bucket
  rw [eu]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · rw [List.getElem?_append_left lt]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem cut_after {k : Std.U128} {es l r : Entries} (sorted : Ordered (fun k : Std.U128 => k.val) es)
    (cut : Cut (fun k : Std.U128 => k.val) k es l none r) (n : Std.Usize) : Ordered (fun k : Std.U128 => k.val) (l ++ (k,n) :: r) := by
  simpa using cut.sorted sorted n

abbrev laterRun (w : Waiting) (k : Std.U128) (t : Std.U64) : Result Waiting := do
  let (e, entry_back) ← BTreeMap.entry core.alloc.AllocatorCloneGlobal core.cmp.OrdU128 w.later k
  let (b, or_insert_back) ← entry.Entry.or_insert core.cmp.OrdU128 core.alloc.AllocatorCloneGlobal e (alloc.vec.Vec.len w.buckets)
  if b = alloc.vec.Vec.len w.buckets then do
    let v ← alloc.vec.Vec.push w.buckets (alloc.vec.Vec.new Std.U64)
    let (v1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U64)) v b
    let v2 ← alloc.vec.Vec.push v1 t
    ok { w with later := entry_back (or_insert_back b), buckets := index_mut_back v2, last := some (k,b) }
  else do
    let (v1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U64)) w.buckets b
    let v2 ← alloc.vec.Vec.push v1 t
    ok { w with later := entry_back (or_insert_back b), buckets := index_mut_back v2, last := some (k,b) }

/-- A later visit gets its place when its first reference comes. -/
theorem to_later (w : Waiting) (good : Good w) (k : Std.U128) (t : Std.U64) (after : w.priority.val < k.val)
    (room : (waits w).length < Usize.max) (space : Space w (laterRun w k t)) : Pushed w k t (laterRun w k t) := by
  have len : (alloc.vec.Vec.len w.buckets).val = w.buckets.val.length := by simp
  obtain ⟨l,h,r,run,cut⟩ := split.spec law k good.ordered
  cases h with
  | some e =>
    obtain ⟨k',b⟩ := e
    have same : k' = k := UScalar.eq_of_val_eq (cut.equal _ rfl)
    subst same
    have join : w.later.entries = l ++ (k',b) :: r := by rw [cut.join]; simp
    have mem : (k',b) ∈ w.later.entries := by rw [join]; simp
    have old : b ≠ alloc.vec.Vec.len w.buckets := fun e => by
      have := good.inside _ mem; rw [e,len] at this; exact Nat.lt_irrefl _ this
    obtain ⟨v,back,c,at_,push,rest⟩ := to_bucket w good t (k',b) mem room
    obtain ⟨good',perm,size⟩ := rest ⟨l ++ (k',b) :: r,true⟩ (some (k',b)) join.symm (by rintro p ⟨⟩; simp)
    refine ⟨_,?_,good',perm,by dsimp only; omega⟩
    dsimp only at at_
    simp only [laterRun,BTreeMap.entry,run,entry.Entry.or_insert,uncurry,bind_ok,old,ite_false,at_,push]
  | none =>
    have join : w.later.entries = l ++ r := by rw [cut.join]; simp
    have fits : l.length + r.length < Usize.max := by
      have := rows_length good.used
      unfold waits at room
      rw [List.length_append] at room
      rw [join,List.length_append] at this
      rw [join] at room
      omega
    have space : w.buckets.val.length < Usize.max := by
      rcases space with space | ⟨u,ran⟩
      · exact space
      · refine Classical.byContradiction fun no => ?_
        simp only [laterRun,BTreeMap.entry,run,bind_ok,entry.Entry.or_insert,uncurry,fits,ite_true,full no] at ran
        simp at ran
    obtain ⟨u,grown,size,empty,others⟩ := extended w.buckets (alloc.vec.Vec.new Std.U64) space
    have none_ : bucket u w.buckets.val.length = [] := by rw [empty]; simp
    obtain ⟨v,back,c,at_,push,size',here,others'⟩ := grow u (alloc.vec.Vec.len w.buckets) t (by omega) (by rw [len,none_]; simp; scalar_tac)
    rw [len,none_] at here
    obtain ⟨good',perm⟩ := placed w good (k := k) (p := w.priority) len join (cut_after good.ordered cut _) (v := back c) (by omega) (xs := [t]) (by simp)
      (by rw [len,here]; rfl) (fun j ne => (others' j ne).trans (others j (len ▸ ne))) good.fine
      (fun e m => by
        simp only [List.mem_append,List.mem_cons] at m
        rcases m with m | m | m
        · exact good.ahead e (by rw [join]; simp [m])
        · subst m; exact after
        · exact good.ahead e (by rw [join]; simp [m])) (later := ⟨l ++ (k,alloc.vec.Vec.len w.buckets) :: r,true⟩) rfl
      (last := some (k,alloc.vec.Vec.len w.buckets)) (by rintro p ⟨⟩; simp)
    refine ⟨_,?_,good',perm.trans ?_,by dsimp only; omega⟩
    · simp only [laterRun,BTreeMap.entry,run,bind_ok,entry.Entry.or_insert]
      simp only [uncurry,fits,ite_true,bind_ok,grown,at_,push]
    · exact List.perm_middle

/-- `check` is a debug assertion, which release builds leave out. -/
abbrev earlierRun (check : Option Std.Usize → Result Unit) (w : Waiting) (k : Std.U128) (t : Std.U64) : Result Waiting := do
  let (cur, bm, v) ← do
    let (t1, t2) ← core.mem.take Ties.Insts.CoreDefaultDefault w.current
    let ties ← Ties.into_unsorted t1
    let (previous, bm1) ← BTreeMap.insert core.alloc.AllocatorCloneGlobal core.cmp.OrdU128 w.later w.priority (alloc.vec.Vec.len w.buckets)
    check previous
    let v1 ← alloc.vec.Vec.push w.buckets ties
    ok (t2, bm1, v1)
  let bh ← alloc.collections.binary_heap.BinaryHeap.push (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) cur.arrived t
  ok { w with priority := k, current := { cur with arrived := bh }, later := bm, buckets := v }

/-- A reference to an earlier visit than the current one, whose own references then wait. -/
theorem to_earlier {check : Option Std.Usize → Result Unit} (passes : check none = ok ()) (w : Waiting) (good : Good w) (k : Std.U128) (t : Std.U64)
    (before : k.val < w.priority.val) (some_ : ScanTies.all w.current ≠ [])
    (room : (waits w).length < Usize.max) (space : Space w (earlierRun check w k t)) : Pushed w k t (earlierRun check w k t) := by
  have len : (alloc.vec.Vec.len w.buckets).val = w.buckets.val.length := by simp
  obtain ⟨d,fresh,fd,none_⟩ := ScanTies.default_exact
  unfold waits at room
  rw [List.length_append,List.length_map] at room
  obtain ⟨xs,taken,perm⟩ := ScanTies.unsorted_exact w.current (by omega)
  obtain ⟨g,put,fine,arrived⟩ := arrive d fd t
  obtain ⟨l,h,r,run,cut⟩ := split.spec law w.priority good.ordered
  have h0 : h = none := by
    cases h with
    | none => rfl
    | some e =>
      have := cut.equal e rfl
      have := good.ahead e (by rw [cut.join]; simp)
      omega
  subst h0
  have l0 : l = [] := by
    cases l with
    | nil => rfl
    | cons e l =>
      have := cut.before e (by simp)
      have := good.ahead e (by rw [cut.join]; simp)
      omega
  subst l0
  have join : w.later.entries = [] ++ r := by rw [cut.join]; simp
  have fits : ([] ++ (w.priority,alloc.vec.Vec.len w.buckets) :: r).length ≤ Usize.max := by
    have := rows_length good.used
    rw [join] at room this
    simp only [List.nil_append,List.length_cons] at room this ⊢
    omega
  have space : w.buckets.val.length < Usize.max := by
    rcases space with space | ⟨u,ran⟩
    · exact space
    · refine Classical.byContradiction fun no => ?_
      simp only [earlierRun,core.mem.take,fresh,uncurry,taken,BTreeMap.insert,run,Option.map_none,Option.getD_none,fits,ite_true,bind_ok,passes,full no] at ran
      simp at ran
  obtain ⟨u,grown,size,here,others⟩ := extended w.buckets xs space
  obtain ⟨good',perm'⟩ := placed w good (k := w.priority) (p := k) len join (cut_after good.ordered cut _) (v := u) size (xs := xs.val)
    (fun e => some_ (by rw [e] at perm; exact perm.nil_eq.symm)) (len ▸ here) (fun j ne => others j (len ▸ ne)) fine
    (fun e m => by
      simp only [List.nil_append,List.mem_cons] at m
      rcases m with m | m
      · subst m; exact before
      · exact Nat.lt_trans before (good.ahead e (by rw [join]; simp [m])))
    (later := ⟨[] ++ (w.priority,alloc.vec.Vec.len w.buckets) :: r,true⟩) rfl (last := w.last)
    (fun p e => by have := good.last p e; rw [join] at this; dsimp only; simp only [List.nil_append,List.mem_cons] at this ⊢; exact .inr this)
  refine ⟨⟨k,{ d with arrived := g },⟨[] ++ (w.priority,alloc.vec.Vec.len w.buckets) :: r,true⟩,u,w.last⟩,?_,good',perm'.trans ?_,by dsimp only; omega⟩
  · simp only [earlierRun,core.mem.take,fresh,uncurry,taken,BTreeMap.insert,run,Option.map_none,Option.getD_none,fits,ite_true,bind_ok]
    simp only [passes,bind_ok,grown]
    exact (congrArg (· >>= _) put).trans (bind_ok _ _)
  · have one : (ScanTies.all { d with arrived := g }).map (fun t => (k.val,t.val)) = [(k.val,t.val)] := by
      rw [none_] at arrived; rw [arrived.eq_singleton]; rfl
    rw [one]
    exact List.Perm.cons _ (List.Perm.append_right _ (perm.map _))

theorem push_other_exact (w : Waiting) (good : Good w) (k : Std.U128) (t : Std.U64) (other : k ≠ w.priority)
    (room : (waits w).length < Usize.max) (space : Space w (Waiting.push_other w k t)) :
    Pushed w k t (Waiting.push_other w k t) := by
  have other : k.val ≠ w.priority.val := fun e => other (UScalar.eq_of_val_eq e)
  have less : k < w.priority ↔ k.val < w.priority.val := Iff.rfl
  unfold Waiting.push_other at space ⊢
  rw [ScanTies.empty_exact,bind_ok] at space ⊢
  cases e : ScanTies.all w.current with
  | nil =>
    rw [e] at space
    simp only [List.isEmpty_nil,ite_true,BTreeMap.is_empty,bind_ok] at space ⊢
    obtain ⟨g,put,fine,arrived⟩ := arrive w.current good.fine t
    have one : (ScanTies.all { w.current with arrived := g }).map (fun t => (k.val,t.val)) = [(k.val,t.val)] := by
      rw [e] at arrived; rw [arrived.eq_singleton]; rfl
    by_cases none_ : w.later.entries = []
    · simp only [none_,List.isEmpty_nil,ite_true,put,bind_ok]
      refine ⟨_,rfl,{ good with fine := fine, ahead := by simp [none_] },?_,Nat.le_succ _⟩
      unfold waits; dsimp only; rw [one,e]; exact .refl _
    · simp only [List.isEmpty_iff,none_,ite_false,less] at space ⊢
      by_cases lt : k.val < w.priority.val
      · refine ⟨⟨k,{ w.current with arrived := g },w.later,w.buckets,w.last⟩,by
            simp only [lt,ite_true]; exact (congrArg (· >>= _) put).trans (bind_ok _ _),
          { good with fine := fine, ahead := fun e m => Nat.lt_trans lt (good.ahead e m) },?_,Nat.le_succ _⟩
        unfold waits; dsimp only; rw [one,e]; exact .refl _
      · simp only [lt,ite_false] at space ⊢
        exact to_later w good k t (by omega) room space
  | cons x xs =>
    have some_ : ScanTies.all w.current ≠ [] := by simp [e]
    rw [e] at space
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,less] at space ⊢
    by_cases lt : k.val < w.priority.val
    · simp only [lt,ite_true] at space ⊢
      first
      | exact to_earlier (check := fun p => massert (core.option.Option.is_none p)) (Straight.holds _ (by rfl)) w good k t lt some_ room space
      | (have h := to_earlier (check := fun _ => ok ()) rfl w good k t lt some_ room
         simp only [earlierRun,bind_ok] at h
         exact h space)
    · simp only [lt,ite_false] at space ⊢
      exact to_later w good k t (by omega) room space

/-! ## Keys -/

/-- A visit and a sweep as one number, which orders as they do. -/
def code (v : Visit) (s : Nat) : Nat := v.rank.val * 2^96 + v.pass.val * 2^64 + v.archive.val * 2^32 + s

private theorem packed (r p a s : Nat) (hp : p < 2^32) (ha : a < 2^32) (hs : s < 2^32) :
    ((r <<< 96 ||| p <<< 64) ||| a <<< 32) ||| s = r * 2^96 + p * 2^64 + a * 2^32 + s := by
  have one : r <<< 96 ||| p <<< 64 = (r * 2^32 + p) <<< 64 := by
    rw [show r <<< 96 = (r <<< 32) <<< 64 by rw [← Nat.shiftLeft_add],← Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add_eq_or_of_lt hp,Nat.shiftLeft_eq r]
  have two : (r * 2^32 + p) <<< 64 ||| a <<< 32 = ((r * 2^32 + p) * 2^32 + a) <<< 32 := by
    rw [show (r * 2^32 + p) <<< 64 = ((r * 2^32 + p) <<< 32) <<< 32 by rw [← Nat.shiftLeft_add],← Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq (r * 2^32 + p)]
  rw [one,two,← Nat.shiftLeft_add_eq_or_of_lt hs,Nat.shiftLeft_eq]
  omega

theorem sweep_exact (v : Visit) (s : Std.U32) : ∃ k, v.sweep_key s = ok k ∧ k.val = code v s.val := by
  let up (x : Std.U32) : Std.U128 := core.convert.num.FromU128U32.from x
  have wide (x : Std.U32) : (up x).bv.toNat = x.val := core.convert.num.FromU128U32.from_val_eq x
  have small (x : Std.U32) : x.val < 2^32 := x.bv.isLt
  refine ⟨((⟨(up v.rank).bv <<< 96⟩ ||| ⟨(up v.pass).bv <<< 64⟩) ||| ⟨(up v.archive).bv <<< 32⟩) ||| up s,?_,?_⟩
  · unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.sweep_key
    simp only [lift,bind_ok]
    first
    | exact (Straight.pass (Straight.shl _ 96#i32 ⟨by decide,by decide⟩) _).trans
        ((Straight.pass (Straight.shl _ 64#i32 ⟨by decide,by decide⟩) _).trans
          (Straight.pass (Straight.shl _ 32#i32 ⟨by decide,by decide⟩) _))
    | rw [Straight.shlU128 _ 96#i32 ⟨by decide,by decide⟩,Straight.shlU128 _ 64#i32 ⟨by decide,by decide⟩,
        Straight.shlU128 _ 32#i32 ⟨by decide,by decide⟩]
      rfl
  · have shift (x : Std.U32) (n : Nat) (h : n ≤ 96) : ((up x).bv <<< n).toNat = x.val <<< n := by
      rw [BitVec.toNat_shiftLeft,wide]
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.shiftLeft_eq]
      calc x.val * 2^n < 2^32 * 2^n := Nat.mul_lt_mul_of_pos_right (small x) (Nat.two_pow_pos n)
        _ = 2^(32+n) := (Nat.pow_add ..).symm
        _ ≤ 2^128 := Nat.pow_le_pow_right (by decide) (by omega)
    change (((((up v.rank).bv <<< 96) ||| ((up v.pass).bv <<< 64)) ||| ((up v.archive).bv <<< 32)) ||| (up s).bv).toNat = _
    simp only [BitVec.toNat_or]
    rw [shift _ _ (by decide),shift _ _ (by decide),shift _ _ (by decide),wide]
    exact packed _ _ _ _ (small _) (small _) (small _)

private theorem shrU128 (x : Std.U128) (s : Std.I32) (small : (IScalar.hcast .U32 s).val % 128 = s.toNat) :
    Std.U128.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv >>> s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.ushiftRight _ = _
  exact congrArg x.bv.ushiftRight small

theorem visit_exact (k : Std.U128) : ∃ v s, Visit.from_sweep_key k = ok (v,s) ∧ code v s.val = k.val := by
  have low (n : Nat) (x : Std.U128) (e : x.val = k.val / 2^n) : (UScalar.cast .U32 x).val = k.val / 2^n % 2^32 := by
    rw [UScalar.cast_val_eq,e]; rfl
  have down (n : Nat) : (⟨k.bv >>> n⟩ : Std.U128).val = k.val / 2^n := by
    change (k.bv >>> n).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨⟨UScalar.cast .U32 (⟨k.bv >>> 96⟩ : Std.U128),UScalar.cast .U32 (⟨k.bv >>> 64⟩ : Std.U128),UScalar.cast .U32 (⟨k.bv >>> 32⟩ : Std.U128)⟩,UScalar.cast .U32 k,?_,?_⟩
  · unfold Visit.from_sweep_key
    simp (disch := decide) only [lift,bind_ok,Straight.shr,shrU128]
    try rfl
  · unfold code
    dsimp only
    rw [low _ _ (down 96),low _ _ (down 64),low _ _ (down 32),UScalar.cast_val_eq]
    have := k.bv.isLt
    change k.val < 2^128 at this
    change _ + k.val % 2^32 = _
    omega

/-- A member and a position as one number. -/
theorem tie_exact (m i : Std.Usize) (hm : m.val < 2^32) (hi : i.val < 2^32) :
    ((⟨(UScalar.cast .U64 m).bv <<< 32⟩ : Std.U64) ||| UScalar.cast .U64 i).val = m.val * 2^32 + i.val := by
  have wide (x : Std.Usize) (h : x.val < 2^32) : (UScalar.cast .U64 x).bv.toNat = x.val := by
    change (UScalar.cast .U64 x).val = _
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  change (((UScalar.cast .U64 m).bv <<< 32) ||| (UScalar.cast .U64 i).bv).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,wide m hm,wide i hi,Nat.shiftLeft_eq]
  change (m.val * 2^32) % 2^64 ||| i.val = _
  rw [Nat.mod_eq_of_lt (by omega),← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt hi,Nat.shiftLeft_eq]

theorem push_exact (w : Waiting) (good : Good w) (v : Visit) (s : Std.U32) (m i : Std.Usize) (hm : m.val < 2^32) (hi : i.val < 2^32)
    (room : (waits w).length < Usize.max) (space : Space w (Waiting.push w (v,s) m i)) :
    ∃ u, Waiting.push w (v,s) m i = ok u ∧ Good u ∧ (waits u).Perm ((code v s.val,m.val * 2^32 + i.val) :: waits w) ∧
      u.buckets.val.length ≤ w.buckets.val.length + 1 := by
  obtain ⟨k,packs,ek⟩ := sweep_exact v s
  rw [← ek,← tie_exact m i hm hi]
  generalize et : ((⟨(UScalar.cast .U64 m).bv <<< 32⟩ : Std.U64) ||| UScalar.cast .U64 i) = t
  change Pushed w k t _
  have start : Waiting.push w (v,s) m i = (if k = w.priority then do
        let g ← alloc.collections.binary_heap.BinaryHeap.push (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) w.current.arrived t
        ok { w with current := { w.current with arrived := g } }
      else match w.last with
        | none => Waiting.push_other w k t
        | some (l,b) => if l = k then do
              let (v, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U64)) w.buckets b
              let v1 ← alloc.vec.Vec.push v t
              ok { w with buckets := back v1 }
            else Waiting.push_other w k t) := by
    unfold Waiting.push
    simp (disch := decide) only [packs,uncurry,lift,bind_ok,Straight.shl,Straight.shlU64]
    have et : ((⟨(UScalar.cast .U64 m).bv <<< IScalar.toNat 32#i32⟩ : Std.U64) ||| UScalar.cast .U64 i) = t := et
    simp only [et]
    cases w.last <;> rfl
  rw [start] at space ⊢
  by_cases here : k = w.priority
  · subst here; rw [ite_eq_left rfl]; exact to_current w good t
  · rw [ite_eq_right here] at space ⊢
    cases e : w.last with
    | none =>
      rw [e] at space
      exact push_other_exact w good k t here room space
    | some p =>
      obtain ⟨l,b⟩ := p
      rw [e] at space
      dsimp only at space ⊢
      by_cases same : l = k
      · subst same
        rw [ite_eq_left rfl]
        obtain ⟨v,back,c,at_,push,rest⟩ := to_bucket w good t (l,b) (good.last _ e) room
        obtain ⟨good',perm,size⟩ := rest w.later w.last rfl good.last
        refine ⟨_,?_,good',perm,by dsimp only; omega⟩
        dsimp only at at_
        simp only [at_,push,bind_ok,uncurry,e]
      · rw [ite_eq_right same] at space ⊢; exact push_other_exact w good k t here room space

/-! ## Taking the next one -/

/-- `x` comes no later than `y`. -/
def Before (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem refill_none (w : Waiting) (none_ : w.later.entries = []) :
    Waiting.refill w = ok (.Err bald_failure.Failure.Malformed,{ w with later := ⟨[],w.later.allocated⟩ }) := by
  unfold Waiting.refill
  simp only [BTreeMap.pop_first,none_,List.head?_nil,List.tail_nil,bind_ok,uncurry,core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]

/-- The next visit's references become the current ones. -/
theorem refill_exact (w : Waiting) (good : Good w) (empty : ScanTies.all w.current = []) (some_ : w.later.entries ≠ []) :
    ∃ u, Waiting.refill w = ok (.Ok (),u) ∧ Good u ∧ (waits u).Perm (waits w) ∧ ScanTies.all u.current ≠ [] ∧
      u.buckets.val.length = w.buckets.val.length := by
  obtain ⟨⟨k,b⟩,es,join⟩ := List.exists_cons_of_ne_nil some_
  have mem : (k,b) ∈ w.later.entries := by rw [join]; simp
  have inside := good.inside _ mem
  have ordered := good.ordered
  have apart := good.apart
  rw [join] at ordered apart
  obtain ⟨first,ordered⟩ := List.pairwise_cons.mp ordered
  obtain ⟨alone,apart⟩ := List.pairwise_cons.mp apart
  dsimp only at inside alone first
  obtain ⟨⟨v,back⟩,at_,ev,ef⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec w.buckets b inside)
  obtain ⟨t,made,fine,perm⟩ := ScanTies.new_exact v
  have here : bucket w.buckets b.val = v.val := by
    unfold bucket; rw [List.getElem?_eq_getElem inside,ev]; rfl
  have none_ : (alloc.vec.Vec.new Std.U64).val = [] := by simp
  have others (j : Nat) (ne : j ≠ b.val) : bucket (back (alloc.vec.Vec.new Std.U64)) j = bucket w.buckets j := by
    rw [ef]; unfold bucket; simp [ne.symm]
  have size : (back (alloc.vec.Vec.new Std.U64)).val.length = w.buckets.val.length := by rw [ef]; simp
  have sub (e) (m : e ∈ es) : e ∈ w.later.entries := by rw [join]; simp [m]
  refine ⟨⟨k,t,⟨es,w.later.allocated⟩,back (alloc.vec.Vec.new Std.U64),w.last.bind fun p => if p.1 != k then some p else none⟩,?_,
    ⟨fine,ordered,first,?_,apart,?_,?_⟩,?_,?_,size⟩
  · unfold Waiting.refill
    have at_ := (alloc.vec.Vec.index_mut_slice_index w.buckets b).trans at_
    simp only [BTreeMap.pop_first,join,List.head?_cons,List.tail_cons,bind_ok,uncurry,core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,at_,core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,made]
    rcases w.last with _ | ⟨last,_⟩
    · simp [core.option.Option.filter]
    have is : last = k ↔ last.val = k.val := UScalar.eq_equiv last k
    by_cases same : last.val = k.val <;> simp [same,is,core.option.Option.filter,Waiting.refill.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairU128UsizeBool,
      Waiting.refill.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairU128UsizeBool.call_once]
  · dsimp only; rw [size]; exact fun e m => good.inside e (sub e m)
  · dsimp only; intro e m
    rw [others _ (alone e m).symm]; exact good.used e (sub e m)
  · dsimp only; intro p e
    cases l : w.last with
    | none => simp [l] at e
    | some q =>
      simp only [l,Option.bind_some,Option.ite_none_right_eq_some,Option.some.injEq,bne_iff_ne,ne_eq] at e
      obtain ⟨ne,rfl⟩ := e
      have := good.last _ l
      rw [join] at this
      rcases List.mem_cons.mp this with eq | m
      · subst eq; exact absurd rfl ne
      · exact m
  · unfold waits; dsimp only
    rw [empty,join,rows_same (f := bucket w.buckets) fun e m => others _ (alone e m).symm]
    simp only [rows,List.map_nil,List.nil_append,List.flatMap_cons,here]
    exact List.Perm.append_right _ (perm.map _)
  · intro e
    rw [e] at perm
    exact good.used _ mem (here.trans perm.nil_eq.symm)

/-- The least of the current visit's references comes before every other. -/
theorem take_exact (w : Waiting) (good : Good w) (some_ : ScanTies.all w.current ≠ []) :
    ∃ x t, Ties.pop w.current = ok (some x,t) ∧ Good { w with current := t } ∧
      (waits w).Perm ((w.priority.val,x.val) :: waits { w with current := t }) ∧
      (∀ y ∈ waits w, Before (w.priority.val,x.val) y) ∧ (ScanTies.all w.current).Perm (x :: ScanTies.all t) ∧
      Ties.peek w.current = ok (some x) := by
  obtain ⟨x,t,run,fine,perm,⟨_,least⟩,seen⟩ := ScanTies.pop_exact w.current good.fine some_
  refine ⟨x,t,run,{ good with fine := fine },List.Perm.append_right _ (perm.map _),fun y m => ?_,perm,seen⟩
  rcases List.mem_append.mp m with m | m
  · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact .inr ⟨rfl,least z mz⟩
  · obtain ⟨e,me,m⟩ := List.mem_flatMap.mp m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact .inl (good.ahead e me)

/-- What `pop` gives if anything waits: the earliest reference, whose position is in the low half of its tie. -/
def Popped (w : Waiting) (r : Result (Option (Visit × Std.U32 × Std.Usize) × Waiting)) : Prop :=
  ∃ v s i t u, r = ok (some (v,s,i),u) ∧ Good u ∧ (waits w).Perm ((code v s.val,t) :: waits u) ∧ i.val = t % 2^32 ∧
    (∀ y ∈ waits w, Before (code v s.val,t) y) ∧ u.priority.val = code v s.val ∧ u.buckets.val.length = w.buckets.val.length

theorem popped (w : Waiting) (good : Good w) (some_ : ScanTies.all w.current ≠ []) : Popped w (do
      let (o, t) ← Ties.pop w.current
      let cf ← core.option.TryOption.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (visit, sweep) ← Visit.from_sweep_key w.priority
        let i ← lift (UScalar.cast .U32 val)
        let i1 ← lift (UScalar.cast .Usize i)
        ok (some (visit, sweep, i1), { w with current := t })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ← core.option.FromResidual.from_residual (Visit × Std.U32 × Std.Usize) residual
        ok (o1, { w with current := t })) := by
  obtain ⟨x,t,run,good',perm,least,_,_⟩ := take_exact w good some_
  obtain ⟨v,s,read,is⟩ := visit_exact w.priority
  refine ⟨v,s,UScalar.cast .Usize (UScalar.cast .U32 x),x.val,{ w with current := t },?_,good',is ▸ perm,?_,is ▸ least,is.symm,rfl⟩
  · simp only [run,read,bind_ok,uncurry,core.option.TryOption.branch,core.option.Try.branch,lift]
  · rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) ?_)
    exact Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e])

theorem pop_exact (w : Waiting) (good : Good w) :
    (waits w = [] → ∃ u, Waiting.pop w = ok (none,u) ∧ Good u ∧ waits u = []) ∧ (waits w ≠ [] → Popped w (Waiting.pop w)) := by
  unfold Waiting.pop
  rw [ScanTies.empty_exact,bind_ok]
  cases e : ScanTies.all w.current with
  | cons x xs =>
    refine ⟨fun h => by simp [waits,e] at h,fun _ => ?_⟩
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact popped w good (by simp [e])
  | nil =>
    simp only [List.isEmpty_nil,ite_true]
    by_cases l : w.later.entries = []
    · refine ⟨fun _ => ⟨{ w with later := ⟨[],w.later.allocated⟩ },?_,?_,by simp [waits,e,rows]⟩,fun h => absurd (by simp [waits,e,l,rows]) h⟩
      · rw [refill_none w l]
        simp only [bind_ok,uncurry,core.result.Result.ok,core.option.TryOption.branch,core.option.Try.branch,core.option.FromResidual.from_residual]
      · exact { good with ordered := .nil, ahead := by simp, inside := by simp, apart := .nil, used := by simp, last := fun p h => l ▸ good.last p h }
    · obtain ⟨u,run,good',perm,some_,size⟩ := refill_exact w good e l
      refine ⟨fun h => ?_,fun _ => ?_⟩
      · rw [h] at perm
        have := perm.eq_nil
        simp [waits,some_] at this
      · obtain ⟨v,s,i,t,z,run',good'',perm',low,least,now,size'⟩ := popped u good' some_
        refine ⟨v,s,i,t,z,?_,good'',perm.symm.trans perm',low,fun y m => least y (perm.symm.mem_iff.mp m),now,size'.trans size⟩
        rw [run]
        simp only [bind_ok,uncurry,core.result.Result.ok,core.option.TryOption.branch,core.option.Try.branch] at run' ⊢
        exact run'

/-- `discard_current` drops only references to that member, and only the current visit's. -/
theorem discard_exact (w : Waiting) (good : Good w) (m : Std.Usize) :
    ∃ u, ∃ gone : List Nat, Waiting.discard_current w m = ok u ∧ Good u ∧ (waits w).Perm (gone.map (fun t => (w.priority.val,t)) ++ waits u) ∧
      (∀ t ∈ gone, t / 2^32 = m.val) ∧ u.priority = w.priority ∧ u.buckets.val.length = w.buckets.val.length := by
  suffices h : ∃ u : Waiting, ∃ gone : List Nat, Waiting.discard_current_loop w m = ok (u.priority,u.current,u.later,u.buckets,u.last) ∧ Good u ∧
      (waits w).Perm (gone.map (fun t => (w.priority.val,t)) ++ waits u) ∧ (∀ t ∈ gone, t / 2^32 = m.val) ∧ u.priority = w.priority ∧
      u.buckets.val.length = w.buckets.val.length by
    obtain ⟨u,gone,run,rest⟩ := h
    refine ⟨u,gone,?_,rest⟩
    unfold Waiting.discard_current
    simp only [run,bind_ok,uncurry]
  unfold Waiting.discard_current_loop
  generalize size : (ScanTies.all w.current).length = n
  induction n generalizing w with
  | zero =>
    have none_ := List.eq_nil_of_length_eq_zero size
    obtain ⟨o,seen,_,least⟩ := ScanTies.peek_exact w.current good.fine
    have : o = none := by
      cases o with
      | none => rfl
      | some x => have := (least x rfl).1; simp [none_] at this
    subst this
    refine ⟨w,([] : List Nat),?_,good,.refl _,by simp,rfl,rfl⟩
    apply LoopRounds.last
    unfold Waiting.discard_current_loop.body
    simp only [seen,bind_ok,core.option.Option.is_some_and,Bool.false_eq_true,ite_false]
  | succ n ih =>
    have some_ : ScanTies.all w.current ≠ [] := by intro e; simp [e] at size
    obtain ⟨x,t,run,good',perm,_,shorter,seen⟩ := take_exact w good some_
    have half : (⟨x.bv >>> 32⟩ : Std.U64).val = x.val / 2^32 := by
      change (x.bv >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    have same : (UScalar.cast .Usize (⟨x.bv >>> 32⟩ : Std.U64) = m) ↔ x.val / 2^32 = m.val := by
      rw [UScalar.eq_equiv,UScalar.cast_val_eq,half]
      have : x.val / 2^32 < 2^32 := by have := x.bv.isLt; change x.val < 2^64 at this; omega
      have wide : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e])
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this wide)]
    have asked : core.option.Option.is_some_and Waiting.discard_current.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool (some x) m =
        ok (decide (x.val / 2^32 = m.val)) := by
      rw [← decide_eq_decide.mpr same]
      unfold core.option.Option.is_some_and
      simp (disch := decide) only [Waiting.discard_current.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,
        Waiting.discard_current.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,lift,bind_ok,Straight.shr,Straight.shrU64]
      rfl
    by_cases this_ : x.val / 2^32 = m.val
    · obtain ⟨u,gone,run',good'',perm',are,now,len⟩ := ih { w with current := t } good' (by have := shorter.length_eq; simp at this; dsimp only; omega)
      refine ⟨u,x.val :: gone,?_,good'',perm.trans (List.Perm.cons _ perm'),?_,now,len⟩
      · refine (LoopRounds.more ?_).trans run'
        unfold Waiting.discard_current_loop.body
        simp only [seen,asked,this_,decide_true,ite_true,run,bind_ok,uncurry]
      · intro y my
        rcases List.mem_cons.mp my with e | my
        · exact e ▸ this_
        · exact are y my
    · refine ⟨w,([] : List Nat),?_,good,.refl _,by simp,rfl,rfl⟩
      apply LoopRounds.last
      unfold Waiting.discard_current_loop.body
      simp only [seen,asked,this_,decide_false,Bool.false_eq_true,ite_false,bind_ok]

theorem default_exact : ∃ w, Waiting.Insts.CoreDefaultDefault.default = ok w ∧ Good w ∧ waits w = [] ∧ w.buckets.val = [] := by
  obtain ⟨t,run,fine,none_⟩ := ScanTies.default_exact
  have empty : (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)).val = [] := by simp
  refine ⟨⟨0#u128,t,⟨[],false⟩,alloc.vec.Vec.new _,none⟩,?_,⟨fine,.nil,by simp,by simp,.nil,by simp,by simp⟩,by simp [waits,none_,rows],empty⟩
  unfold Waiting.Insts.CoreDefaultDefault.default
  simp only [run,BTreeMap.default,BTreeMap.new,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,bind_ok]
  rfl

#print axioms push_exact
#print axioms pop_exact
#print axioms discard_exact
end ScanQueue

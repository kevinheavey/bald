import ResolveExtractShadows
import ScanRead
import Straight

/-! Which references of a loaded file Bald leaves out before the archive scan: those whose name a named file defines that GNU ld reads before the
provider. `DsoShadows::first` has the first named file behind an archive with the name, and `regular` the first object. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_shadows
namespace ShadowHides
open bald_resolve_extract_shadows.bald_resolve_extract_queue (QueueEntry)
variable {σ : Type} [Foreign σ]
abbrev Order := bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder

/-- The same order as in the translation of its own crate. -/
def scan (o : Order) : _root_.bald_resolve_scan_order.ScanOrder :=
  ⟨o.rank,o.read_until,o.explicit_groups,o.start,o.lld,o.keeps_commons,o.skip_backward,o.skip_backward_from_dsos⟩

/-- What the map has for a name. -/
def held {V : Type} (m : std.collections.hash.map.HashMap Std.Usize V) (k : Std.Usize) : Option V := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

/-- See there. -/
abbrev ReadFirst (o : Order) := ScanReach.ReadFirst (scan o)

theorem lt_pair (a b : Std.U8 × Std.Usize) : core.tuple.PartialOrdPair.lt core.cmp.PartialOrdU8 core.cmp.PartialOrdUsize a b =
    ok (decide (a.1.val < b.1.val ∨ (a.1.val = b.1.val ∧ a.2.val < b.2.val))) := by
  have e (x y : Std.U8) : core.cmp.PartialOrdU8.partial_cmp x y = ok (some (compare x.val y.val)) := rfl
  have f (x y : Std.Usize) : core.cmp.PartialOrdUsize.lt x y = ok (decide (x.val < y.val)) := rfl
  unfold core.tuple.PartialOrdPair.lt
  rw [e,f]
  rcases Nat.lt_trichotomy a.1.val b.1.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,Nat.lt_asymm h,Nat.ne_of_gt h]

theorem read_exact {o : Order} (size : ScanReach.Sized (scan o)) (gnu : o.lld = false) {q : QueueEntry (σ := σ)} {g m f : Std.Usize} (target : q.target = ok m)
    (hg : g.val < o.rank.val.length) (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) :
    ∃ b, read_first o g q f = ok b ∧ (b = true ↔ ReadFirst o g.val m.val f.val) := by
  have back : _root_.bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder.backward o m f = ok (decide (ScanReach.rankOf (scan o) m.val < ScanReach.rankOf (scan o) f.val)) :=
    ScanReach.backward_exact (scan o) gnu m f hm hf
  obtain ⟨c,d,h1,h2,less⟩ := ScanReach.key_order (scan o) size gnu g m f hg hm hf
  have h1 : _root_.bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder.key o g f = ok (c,g) := h1
  have h2 : _root_.bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder.key o m f = ok (d,m) := h2
  unfold read_first ReadFirst ScanReach.ReadFirst
  have target : QueueEntry.target { q with entry := { q.entry with marker := () } } = ok m := target
  simp only [target,bind_ok,back,h1,h2,lt_pair]
  by_cases a : g < f
  · exact ⟨true,by simp [a],by simp [show g.val < f.val from a]⟩
  by_cases b : ScanReach.rankOf (scan o) m.val < ScanReach.rankOf (scan o) f.val
  · exact ⟨true,by simp [a,b],by simp [b]⟩
  · exact ⟨_,by simp only [a,b,decide_false,Bool.false_eq_true,ite_false]; rfl,by
      rw [decide_eq_true_iff,less]; simp [b,show ¬g.val < f.val from a]⟩

/-- A link without the plugin for link-time optimization. -/
structure Usual (s : DsoShadows) (o : Order) (f : Std.Usize) : Prop where
  size : ScanReach.Sized (scan o)
  gnu : o.lld = false
  once : o.read_until = none
  own : ¬(s.lto_objects.start.val ≤ f.val ∧ f.val < s.lto_objects.end.val)

variable {s : DsoShadows} {o : Order} {q : QueueEntry (σ := σ)} {m f k : Std.Usize}

theorem got {V : Type} (h : std.collections.hash.map.HashMap Std.Usize V) (k : Std.Usize) :
    h.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize k = ok (held h k) := by
  rw [std.collections.hash.map.HashMap.get.spec _ _ _ k id (fun _ _ => rfl) (fun _ => rfl)]
  rfl

/-- GNU ld comes to library `l` before it takes the member at `m` for file `f`, if the name is still open then: the library was read before the file and stays, or it comes behind it,
or a group brings the scan back to it first. -/
def Meets (s : DsoShadows) (o : Order) (m f l : Std.Usize) : Prop :=
  (l ∈ s.active_inputs.val ∧ l.val < f.val) ∨ f.val < l.val ∨ (o.grouped l = ok true ∧ ScanReach.Before (ScanReach.visits (scan o) f.val) l.val m.val)

theorem key_lt {o : Order} (size : ScanReach.Sized (scan o)) (gnu : o.lld = false) {l m f : Std.Usize} (hl : l.val < o.rank.val.length) (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) :
    ∃ c d, o.key l f = ok (c,l) ∧ o.key m f = ok (d,m) ∧ (core.tuple.PartialOrdPair.lt core.cmp.PartialOrdU8 core.cmp.PartialOrdUsize (c,l) (d,m) = ok true ↔
      ScanReach.Before (ScanReach.visits (scan o) f.val) l.val m.val) ∧ ∃ b, core.tuple.PartialOrdPair.lt core.cmp.PartialOrdU8 core.cmp.PartialOrdUsize (c,l) (d,m) = ok b := by
  obtain ⟨c,d,h1,h2,less⟩ := ScanReach.key_order (scan o) size gnu l m f hl hm hf
  exact ⟨c,d,h1,h2,by rw [lt_pair,← less]; simp,_,lt_pair _ _⟩

theorem first_exact (size : ScanReach.Sized (scan o)) (gnu : o.lld = false) {l : Std.Usize} (target : q.target = ok m) {g : Bool} (group : o.grouped l = ok g)
    (hl : l.val < o.rank.val.length) (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) :
    ∃ b, conditional_first o l q f = ok b ∧ (b = true ↔ f.val < l.val ∨ (o.grouped l = ok true ∧ ScanReach.Before (ScanReach.visits (scan o) f.val) l.val m.val)) := by
  obtain ⟨c,d,h1,h2,is,b,run⟩ := key_lt size gnu hl hm hf
  have target : QueueEntry.target { q with entry := { q.entry with marker := () } } = ok m := target
  unfold conditional_first
  by_cases more : l > f
  · exact ⟨true,by simp [more],by simp [show f.val < l.val from more]⟩
  have more' : ¬f.val < l.val := more
  cases g with
  | false => exact ⟨false,by simp [more,group],by simp [more',group]⟩
  | true =>
    refine ⟨b,by simp only [more,ite_false,group,bind_ok,ite_true,h1,target,h2,run],?_⟩
    rw [← is,run]; simp [more',group]

open Classical in
/-- What `hides` asks of each library for `--as-needed`. -/
theorem meets_exact (u : Usual s o f) (target : q.target = ok m) (written : q.expression = false) (native : f ∉ s.plugin_inputs.keys) {l : Std.Usize} {g : Bool} (group : o.grouped l = ok g)
    (hl : l.val < o.rank.val.length) (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) :
    DsoShadows.hides.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared22Shared15UsizeBool.call_mut (q,s,f,k,o) l = ok (decide (Meets s o m f l),(q,s,f,k,o)) := by
  obtain ⟨b,run,is⟩ := first_exact u.size u.gnu target group hl hm hf
  have active : s.is_active l = ok (decide (l ∈ s.active_inputs.val)) := by
    have each : ∀ xs : List Std.Usize, List.anyM (core.cmp.PartialEqUsize.eq l) xs = ok (decide (l ∈ xs)) := by
      intro xs
      induction xs with
      | nil => simp [pure]
      | cons x xs ih =>
        rw [List.anyM_cons,show core.cmp.PartialEqUsize.eq l x = ok (decide (l = x)) from rfl]
        by_cases h : l = x
        · subst h; simp [pure]
        · simp [h,ih]
    unfold DsoShadows.is_active core.slice.Slice.contains
    refine (each _).trans ?_
    simp [alloc.vec.Vec.deref]
  have plugin : s.plugin_inputs.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize f = ok false := by
    rw [std.collections.hash.set.HashSet.contains.spec _ _ s.plugin_inputs f id (fun _ _ => rfl) (fun _ => rfl)]
    simpa using native
  obtain ⟨⟨n,⟨⟩⟩,member,fallback,up,after,inner,own_,early,blocked,expr,late⟩ := q
  dsimp only at written
  subst written
  unfold DsoShadows.hides.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared22Shared15UsizeBool.call_mut Meets
  simp only [uncurry,Bool.false_eq_true,ite_false,active,plugin,bind_ok,run,← is]
  by_cases a : l ∈ s.active_inputs.val <;> by_cases lt : l < f <;> simp [a,lt,show (l.val < f.val) = (l < f) from rfl] <;> rfl

open Classical in
/-- What the libraries for `--as-needed` say about a reference. -/
theorem needed_exact (u : Usual s o f) (target : q.target = ok m) (written : q.expression = false) (native : f ∉ s.plugin_inputs.keys) {p : ConditionalProvider}
    (libraries : ∀ l ∈ p.libraries.val, l.val < o.rank.val.length ∧ ∃ g, o.grouped l = ok g) (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) :
    ∃ b, DsoShadows.hides.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4ConditionalProviderBool.call_once (q,s,f,k,o,(false,q)) p = ok b ∧
      (b = true ↔ ∃ l, p.libraries.val.find? (fun l => decide (Meets s o m f l)) = some l ∧ ReadFirst o l.val m.val f.val) := by
  obtain ⟨j,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice p.libraries.deref 0).find
    DsoShadows.hides.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared22Shared15UsizeBool (q,s,f,k,o) (fun l => decide (Meets s o m f l)) (fun l mem => by
      obtain ⟨hl,g,group⟩ := libraries l (by simpa [alloc.vec.Vec.deref] using mem)
      exact meets_exact u target written native group hl hm hf)
  rw [List.drop_zero] at run
  have run : core.slice.iter.IteratorSliceIter.find DsoShadows.hides.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared22Shared15UsizeBool ⟨p.libraries.deref,0⟩
      ({ q with entry := { q.entry with marker := () } },s,f,k,o) = ok (p.libraries.val.find? (fun l => decide (Meets s o m f l)),j) := by
    refine Eq.trans (show _ = _ from run) ?_
    simp [alloc.vec.Vec.deref]
  have rest : ∃ b, core.option.Option.is_some_and DsoShadows.hides.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared15UsizeBool (p.libraries.val.find? (fun l => decide (Meets s o m f l)))
      ((false,{ q with entry := { q.entry with marker := () } }),o,{ q with entry := { q.entry with marker := () } },f) = ok b ∧
      (b = true ↔ ∃ l, p.libraries.val.find? (fun l => decide (Meets s o m f l)) = some l ∧ ReadFirst o l.val m.val f.val) := by
    cases h : p.libraries.val.find? (fun l => decide (Meets s o m f l)) with
    | none => exact ⟨false,rfl,by simp⟩
    | some l =>
      obtain ⟨b,read,is⟩ := read_exact u.size u.gnu (g := l) target (libraries l (List.mem_of_find?_eq_some h)).1 hm hf
      exact ⟨b,(Straight.pass (x := true) rfl _).trans read,by rw [is]; simp⟩
  obtain ⟨b,last,is⟩ := rest
  refine ⟨b,?_,is⟩
  unfold DsoShadows.hides.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4ConditionalProviderBool.call_once
  exact (Straight.pass (x := (⟨p.libraries.deref,0⟩ : core.slice.iter.Iter Std.Usize)) rfl _).trans ((Straight.pass run _).trans last)

open Classical in
/-- **What `hides` says of a reference with an open name.** Whether the file hides the name decides which map counts. The first library for `--as-needed` with the name (`needed`) that GNU ld
comes to while the name is open counts like another named file, except if the file hides the name. -/
theorem hides_exact (u : Usual s o f) (plain : q.upgrade_common = false) (target : q.target = ok m) (key : q.entry.key = ok k)
    (needs : ∀ p, held s.needed k = some p → q.expression = false ∧ f ∉ s.plugin_inputs.keys ∧ ∀ l ∈ p.libraries.val, l.val < o.rank.val.length ∧ ∃ g, o.grouped l = ok g)
    (group : held s.after_group k = none) (inside : ∀ g, held (if q.local then s.regular else s.first) k = some g → g.val < o.rank.val.length)
    (hm : m.val < o.rank.val.length) (hf : f.val < o.rank.val.length) (regular : Bool) :
    ∃ b, s.hides q f o regular = ok b ∧ (b = true ↔ (∃ g, held (if q.local then s.regular else s.first) k = some g ∧ ReadFirst o g.val m.val f.val) ∨
      (q.local = false ∧ ∃ p l, held s.needed k = some p ∧ p.libraries.val.find? (fun l => decide (Meets s o m f l)) = some l ∧ ReadFirst o l.val m.val f.val)) := by
  have rest : ∃ b, core.option.Option.is_some_and DsoShadows.hides.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4ConditionalProviderBool (held s.needed k) (q,s,f,k,o,(false,q)) = ok b ∧
      (b = true ↔ ∃ p l, held s.needed k = some p ∧ p.libraries.val.find? (fun l => decide (Meets s o m f l)) = some l ∧ ReadFirst o l.val m.val f.val) := by
    cases h : held s.needed k with
    | none => exact ⟨false,rfl,by simp⟩
    | some p =>
      obtain ⟨written,native,all⟩ := needs p h
      obtain ⟨b,run,is⟩ := needed_exact (k := k) u target written native all hm hf
      exact ⟨b,run,by rw [is]; simp⟩
  obtain ⟨⟨n,⟨⟩⟩,member,fallback,up,after,inner,own_,early,blocked,expr,late⟩ := q
  dsimp only at plain inside key ⊢
  subst plain
  have again (i) : _root_.bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder.rescanned_at_end o i = ok false := by
    unfold _root_.bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder.rescanned_at_end
    rw [u.once]; simp [core.option.Option.as_ref,core.option.Option.is_some_and]
  have none_ {V : Type} {h : std.collections.hash.map.HashMap Std.Usize V} (e : h.entries.isEmpty = true) : held h k = none := by
    unfold held; rw [List.isEmpty_iff.mp e]; rfl
  have no_code : DsoShadows.hides.closure_2.Insts.CoreOpsFunctionFnTupleBool.call (o,s,f,k) () = ok false := by
    unfold DsoShadows.hides.closure_2.Insts.CoreOpsFunctionFnTupleBool.call
    refine (Straight.pass (x := false) (congrArg ok u.gnu) _).trans ?_
    refine (Straight.pass (x := false) ?_ _).trans rfl
    unfold core.ops.range.Range.contains
    have e (x y : Std.Usize) : core.cmp.PartialOrdUsize.le x y = ok (decide (x.val ≤ y.val)) := rfl
    have g (x y : Std.Usize) : core.cmp.PartialOrdUsize.lt x y = ok (decide (x.val < y.val)) := rfl
    rw [e]
    by_cases h : s.lto_objects.start.val ≤ f.val
    · have : ¬f.val < s.lto_objects.end.val := fun n => u.own ⟨h,n⟩
      simp only [h,decide_true,bind_ok,Bool.not_true,Bool.false_eq_true,ite_false]
      exact (g _ _).trans (congrArg ok (decide_eq_false this))
    · simp [h]
  cases own_ with
  | true =>
    simp only [ite_true] at inside ⊢
    have own : ∃ b, s.hides_regular ⟨⟨n,()⟩,member,fallback,false,after,inner,true,early,blocked,expr,late⟩ f o = ok b ∧ (b = true ↔ ∃ g, held s.regular k = some g ∧ ReadFirst o g.val m.val f.val) := by
      unfold DsoShadows.hides_regular
      simp only [key,got,bind_ok]
      cases h : held s.regular k with
      | none => exact ⟨false,by simp [core.option.Option.is_some_and],by simp⟩
      | some g =>
        obtain ⟨b,run,is⟩ := read_exact u.size u.gnu (g := g) target (inside g h) hm hf
        exact ⟨b,run,by rw [is]; simp⟩
    unfold DsoShadows.hides
    simp only [ite_true,target,again,bind_ok,Bool.false_eq_true,ite_false]
    obtain ⟨b,run,is⟩ := own
    refine ⟨b,?_,by rw [is]; simp⟩
    split
    · split <;> exact run
    · exact run
  | false =>
    simp only [Bool.false_eq_true,ite_false] at inside ⊢
    have set_ : ∃ b, s.codegen.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize k = ok b :=
      ⟨_,std.collections.hash.set.HashSet.contains.spec _ _ s.codegen k id (fun _ _ => rfl) (fun _ => rfl)⟩
    obtain ⟨c,code⟩ := set_
    obtain ⟨z,last,final⟩ := rest
    have last : core.option.Option.is_some_and DsoShadows.hides.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4ConditionalProviderBool (held s.needed k)
        (⟨⟨n,()⟩,member,fallback,false,after,inner,false,early,blocked,expr,late⟩,s,f,k,o,(false,⟨⟨n,()⟩,member,fallback,false,after,inner,false,early,blocked,expr,late⟩)) = ok z := last
    have empty_ : s.needed.entries.isEmpty = true → z = false := fun e => by
      rw [none_ e] at last
      exact (by simpa [core.option.Option.is_some_and] using last : false = z).symm
    unfold DsoShadows.hides
    simp only [Bool.false_eq_true,ite_false,key,target,again,got,bind_ok,no_code,code,ite_self,std.collections.hash.map.HashMap.is_empty,last]
    simp only [true_and,final.symm]
    cases h : held s.first k with
    | none =>
      refine ⟨z,?_,by simp⟩
      by_cases e2 : s.needed.entries.isEmpty = true
      · rw [empty_ e2]
        cases e1 : s.first.entries.isEmpty <;> cases e3 : s.after_group.entries.isEmpty <;> simp [group,core.option.Option.is_some_and]
      · cases e1 : s.first.entries.isEmpty <;> simp [e2,group,core.option.Option.is_some_and]
    | some g =>
      have some_ : s.first.entries.isEmpty = false := by
        cases e : s.first.entries.isEmpty with
        | false => rfl
        | true => rw [none_ e] at h; cases h
      have same : DsoShadows.hides.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call (false,⟨⟨n,()⟩,member,fallback,false,after,inner,false,early,blocked,expr,late⟩) g = ok true := rfl
      obtain ⟨b,run,is⟩ := read_exact u.size u.gnu (g := g) target (inside g h) hm hf
      refine ⟨b || z,?_,by rw [Bool.or_eq_true,is]; simp⟩
      simp only [some_,Bool.false_eq_true,ite_false,same,bind_ok,ite_true,run,group,core.option.Option.is_some_and]
      cases b <;> simp
#print axioms hides_exact
end ShadowHides

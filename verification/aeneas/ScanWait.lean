import ScanTurn
import PartialLoop

/-! What a loaded member asks for waits for the next visits: `wait_for_next_visits` gives every
new reference its time, or a later member of the same archive that has the name too. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_resolve_extract_pipeline bald_resolve_extract_waiting.scan
open ScanVisits PartialLoop
set_option linter.unusedSimpArgs false
namespace ScanWait
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Entry := bald_resolve_extract_queue.QueueEntry
abbrev Rows := Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta × Slice (Option bald_resolve_lazy_table.EntryRef)

/-- A reference, with the visit and sweep that it waits for. -/
abbrev Row := Entry × Visit × Std.U32

section
variable {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Rows)) (members : M) (order : ScanOrder)
  (visit : Visit) (sweep : Std.U32) (extracted : Std.Usize)

/-- The time of one reference that `extracted` makes. If the member is behind the scan and another one
of the archive that is still ahead has the name, that one takes its place in this sweep. -/
def moved (q : Entry) : Result Row := do
  let target ← q.target
  let (next, later) ← order.next_sweep target (visit,sweep) extracted
  let same ← bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq next visit
  if same then
    if target < extracted then
      let twice ← q.entry.dup
      if twice then
        let o ← bald_resolve_extract_chosen.later_provider inst members order q extracted
        match o with
        | none => ok (q,next,later)
        | some m => do
          let i ← bald_resolve_lazy_providers.MemberIndex.new m
          let b ← order.blocks m extracted
          ok ({ q with member := i, blocked := b },next,sweep)
      else ok (q,next,later)
    else ok (q,next,later)
  else ok (q,next,later)

/-- The rows go into the queue one after the other, from position `head` on. -/
inductive Queued (live : Slice Bool) (head : Nat) (w : Waiting) : List Row → Waiting → Prop
  | nil : Queued live head w [] w
  | snoc {rows w1 w2 passed passed'} {row : Row} {m i : Std.Usize} : Queued live head w rows w1 → row.1.target = ok m →
      i.val = head + rows.length → bald_resolve_extract_drain.wait (σ := σ) w1 passed live (row.2.1,row.2.2) m i = ok (w2,passed') →
      Queued live head w (rows ++ [row]) w2

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem set_drop {l : List Entry} {n : Nat} {x : Entry} (h : n < l.length) : (l.set n x).drop n = x :: l.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h),List.getElem_set_self]
  congr 1
  rw [List.drop_set_of_lt (by omega)]

abbrev Walk := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut Entry)

/-- The loop has given these rows their time, and the others are as they were. -/
structure Midway (live : Slice Bool) (l : Slice Entry) (head : Std.Usize) (pending : Waiting) (iter : Walk) (back : Walk → Walk)
    (scan : bald_resolve_extract_drain.Scan (σ := σ)) (rows : List Row) : Prop where
  same : iter.iter.slice = l
  at_ : iter.iter.i = rows.length
  count : iter.count.val = rows.length
  fits : rows.length ≤ l.val.length
  each : List.Forall₂ (fun q r => moved inst members order visit sweep extracted q = ok r) (l.val.take rows.length) rows
  queued : Queued (σ := σ) live head.val pending rows scan.pending
  gives : ∀ e : Walk, e.iter.slice.val.length = l.val.length → (back e).iter.slice.val = rows.map Prod.fst ++ e.iter.slice.val.drop rows.length

/-- The next reference of the queue, and what a change to it does. -/
theorem walk_next {iter : Walk} {y} (h : core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut Entry) iter = ok y) :
    (∀ q, iter.iter.slice.val[iter.iter.i]? = some q → y.1 = some (iter.count,q) ∧ y.2.1.iter = { iter.iter with i := iter.iter.i + 1 } ∧
      y.2.1.count.val = iter.count.val + 1 ∧ ∀ (e : Walk) c x, (y.2.2 e (some (c,x))).iter.slice.val = e.iter.slice.val.set iter.iter.i x) ∧
    (iter.iter.slice.val[iter.iter.i]? = none → y.1 = none ∧ y.2.1.iter = iter.iter ∧ ∀ e : Walk, y.2.2 e none = e) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next_mut at h
  obtain ⟨⟨o,rest,back⟩,step,h⟩ := bound h
  change core.slice.iter.IteratorIterMut.next iter.iter = _ at step
  unfold core.slice.iter.IteratorIterMut.next at step
  constructor
  · intro q found
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
    have lt' : iter.iter.i < iter.iter.slice.len.val := by simpa using lt
    rw [dite_eq_left lt'] at step
    simp only [Result.ok.injEq,Prod.mk.injEq] at step
    obtain ⟨rfl,rfl,rfl⟩ := step
    obtain ⟨n,sum,h⟩ := bound h
    have en : n.val = iter.count.val + 1 := by
      have := UScalar.add_equiv iter.count 1#usize
      rw [sum] at this
      simpa using this.2.1
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨?_,rfl,en,fun e c x => ?_⟩
    · dsimp only
      rw [← eq]
      rfl
    · simp [Slice.setAtNat]
  · intro none_
    have past := List.getElem?_eq_none_iff.mp none_
    have past' : ¬iter.iter.i < iter.iter.slice.len.val := by simpa using past
    rw [dite_eq_right past'] at step
    simp only [Result.ok.injEq,Prod.mk.injEq] at step
    obtain ⟨rfl,rfl,rfl⟩ := step
    cases ok_inj (show ok (none,(⟨iter.iter,iter.count⟩ : Walk),_) = ok y from h)
    exact ⟨rfl,rfl,fun _ => rfl⟩

theorem loop_exact {live : Slice Bool} {l : Slice Entry} {scan : bald_resolve_extract_drain.Scan (σ := σ)} {head : Std.Usize} {y}
    (room : head.val + l.val.length ≤ Usize.max)
    (run : bald_resolve_extract_drain.wait_for_next_visits_loop inst ⟨⟨l,0⟩,0#usize⟩ (fun e => e) members scan live visit sweep extracted head order = ok y) :
    ∃ rows : List Row, List.Forall₂ (fun q r => moved inst members order visit sweep extracted q = ok r) l.val rows ∧
      y.2.iter.slice.val = rows.map Prod.fst ∧ Queued (σ := σ) live head.val scan.pending rows y.1.pending := by
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop at run
  refine Gives.loops (fun x => ∃ rows, Midway inst members order visit sweep extracted live l head scan.pending x.1 x.2.1 x.2.2 rows)
    (post := fun y => ∃ rows : List Row, List.Forall₂ (fun q r => moved inst members order visit sweep extracted q = ok r) l.val rows ∧
      y.2.iter.slice.val = rows.map Prod.fst ∧ Queued (σ := σ) live head.val scan.pending rows y.1.pending) ?_
    ⟨[],rfl,rfl,rfl,Nat.zero_le _,by simp,.nil,fun e _ => by simp⟩ y run
  rintro ⟨iter,back,now⟩ ⟨rows,mid⟩
  dsimp only at mid ⊢
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body
  refine Gives.step fun ⟨o,iter1,change_⟩ step => ?_
  obtain ⟨more,stop⟩ := walk_next step
  rw [mid.same,mid.at_] at more stop
  cases found : l.val[rows.length]? with
  | none =>
    obtain ⟨none_,after,rest⟩ := stop found
    dsimp only at none_ after rest
    subst none_
    refine Gives.ret ⟨rows,?_,?_,mid.queued⟩
    · have past := List.getElem?_eq_none_iff.mp found
      have each := mid.each
      rwa [List.take_of_length_le past] at each
    · have past := List.getElem?_eq_none_iff.mp found
      have last : iter1.iter.slice = l := by rw [after]; exact mid.same
      dsimp only
      rw [rest,mid.gives _ (by rw [last]),last,List.drop_eq_nil_of_le past,List.append_nil]
  | some q =>
    obtain ⟨is,after,count,rest⟩ := more q found
    dsimp only at is after count rest
    subst is
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
    intro r ran
    obtain ⟨i,at1,at2,ei⟩ := Straight.plusSize head iter.count (by rw [mid.count]; omega)
    simp only [uncurry,at1,at2,lift,bind_ok] at ran
    obtain ⟨target,h1,ran⟩ := bound ran
    obtain ⟨⟨u,t⟩,h2,ran⟩ := bound ran
    obtain ⟨b,h3,ran⟩ := bound ran
    obtain ⟨⟨iter2,o1,b1,t1,back1⟩,h4,ran⟩ := bound ran
    obtain ⟨m,h5,ran⟩ := bound ran
    obtain ⟨⟨w,bs⟩,h6,last⟩ := bound ran
    have claim : iter2 = iter1 ∧ (∀ x e, back1 x e = change_ e (some (iter.count,x))) ∧
        moved inst members order visit sweep extracted q = ok ({ q with member := o1, blocked := b1 },u,t1) := by
      unfold moved
      change q.target = ok target at h1
      rw [h1]
      simp only [bind_ok,h2,h3,uncurry]
      cases b with
      | false => cases ok_inj h4; exact ⟨rfl,fun _ _ => rfl,rfl⟩
      | true =>
        by_cases behind : target < extracted
        · simp only [behind,ite_true] at h4 ⊢
          obtain ⟨d,h7,h4⟩ := bound h4
          change q.entry.dup = ok d at h7
          rw [h7]
          simp only [bind_ok]
          cases d with
          | false => cases ok_inj h4; exact ⟨rfl,fun _ _ => rfl,rfl⟩
          | true =>
            simp only [ite_true] at h4 ⊢
            obtain ⟨o,h8,h4⟩ := bound h4
            change bald_resolve_extract_chosen.later_provider inst members order q extracted = ok o at h8
            rw [h8]
            simp only [bind_ok]
            obtain ⟨⟨o3,b3,i3,back3⟩,h9,h4⟩ := bound h4
            cases ok_inj h4
            cases o with
            | none => cases ok_inj h9; exact ⟨rfl,fun _ _ => rfl,rfl⟩
            | some later =>
              obtain ⟨o4,h10,h9⟩ := bound h9
              obtain ⟨b4,h11,h9⟩ := bound h9
              cases ok_inj h9
              simp only [h10,h11,bind_ok]
              simp
        · simp only [behind,ite_true,ite_false] at h4 ⊢
          cases ok_inj h4; exact ⟨rfl,fun _ _ => rfl,rfl⟩
    obtain ⟨rfl,change1,move⟩ := claim
    have size : (rows ++ [(({ q with member := o1, blocked := b1 },u,t1) : Row)]).length = rows.length + 1 := by simp
    cases ok_inj last
    refine ⟨rows ++ [({ q with member := o1, blocked := b1 },u,t1)],?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp only; rw [after]; exact mid.same
    · dsimp only; rw [after,size]
    · dsimp only; rw [count,mid.count,size]
    · rw [size]; exact lt
    · rw [size,List.take_add_one,found]
      exact List.rel_append mid.each (.cons move .nil)
    · exact .snoc mid.queued h5 (by rw [ei,mid.count]) h6
    · intro e he
      dsimp only
      rw [change1,mid.gives _ (by rw [rest,List.length_set]; exact he),rest,set_drop (by omega),size,List.map_append,List.append_assoc]
      rfl

theorem waits_exact {live : Slice Bool} {queue queue' : Slice Entry} {scan scan' : bald_resolve_extract_drain.Scan (σ := σ)} {head : Std.Usize} {position : Std.Usize}
    {lazy : bald_resolve_lazy_table.LazyTable}
    (run : bald_resolve_extract_drain.wait_for_next_visits inst lazy members (queue,live) scan (visit,sweep,position) (extracted,head) = ok (queue',scan')) :
    ∃ rows : List Row, List.Forall₂ (fun q r => moved inst members lazy.order visit sweep extracted q = ok r) (queue.val.drop head.val) rows ∧
      queue'.val = queue.val.take head.val ++ rows.map Prod.fst ∧ Queued (σ := σ) live head.val scan.pending rows scan'.pending := by
  unfold bald_resolve_extract_drain.wait_for_next_visits at run
  simp only [uncurry] at run
  obtain ⟨order,h1,run⟩ := bound run
  cases ok_inj (show ok lazy.order = ok order from h1)
  obtain ⟨⟨s,back⟩,h2,run⟩ := bound run
  obtain ⟨inside,es,eb⟩ : head.val ≤ queue.val.length ∧ s.val = queue.val.drop head.val ∧
      ∀ t : Slice Entry, t.val.length = s.val.length → (back t).val = queue.val.take head.val ++ t.val := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut _ _ = _ at h2
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at h2
    split at h2
    · rename_i h
      cases ok_inj h2
      have h : head.val ≤ queue.val.length := by simpa using h
      refine ⟨h,by simp,fun t ht => ?_⟩
      have ht : t.val.length = queue.val.length - head.val := by simpa using ht
      simp only [Slice.from_val,List.setSlice!]
      change queue.val.take head.val ++ t.val.take (min t.val.length (queue.val.length - head.val)) ++
        queue.val.drop (head.val + min t.val.length (queue.val.length - head.val)) = _
      rw [ht,Nat.min_self,List.take_of_length_le (Nat.le_of_eq ht),List.drop_eq_nil_of_le (by omega),List.append_nil]
    · simp at h2
  obtain ⟨⟨im,back2⟩,h3,run⟩ := bound run
  cases ok_inj (show ok ((⟨s,0⟩ : core.slice.iter.IterMut Entry),fun it : core.slice.iter.IterMut Entry => it.slice) = ok (im,back2) from h3)
  obtain ⟨⟨it,back3⟩,h4,run⟩ := bound run
  cases ok_inj (show ok ((⟨⟨s,0⟩,0#usize⟩ : Walk),core.iter.adapters.enumerate.Enumerate.iter) = ok (it,back3) from h4)
  obtain ⟨⟨scan1,e⟩,h5,run⟩ := bound run
  cases ok_inj run
  have len : head.val + s.val.length = queue.val.length := by rw [es,List.length_drop]; omega
  obtain ⟨rows,each,wrote,queued⟩ := loop_exact inst members lazy.order visit sweep extracted (by rw [len]; exact queue.property) h5
  dsimp only at wrote queued
  refine ⟨rows,es ▸ each,?_,queued⟩
  rw [eb _ (by rw [wrote,List.length_map]; exact each.length_eq.symm),wrote]

/-- The names of the visit stay. -/
theorem waits_names {live : Slice Bool} {queue queue' : Slice Entry} {scan scan' : bald_resolve_extract_drain.Scan (σ := σ)} {head : Std.Usize} {position : Std.Usize}
    {lazy : bald_resolve_lazy_table.LazyTable}
    (run : bald_resolve_extract_drain.wait_for_next_visits inst lazy members (queue,live) scan (visit,sweep,position) (extracted,head) = ok (queue',scan')) :
    scan'.defined = scan.defined := by
  unfold bald_resolve_extract_drain.wait_for_next_visits at run
  simp only [uncurry] at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨scan1,e⟩,h,run⟩ := bound run
  cases ok_inj run
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop at h
  refine Gives.loops (fun x => x.2.2.defined = scan.defined) (post := fun y => y.1.defined = scan.defined) ?_ rfl _ h
  rintro ⟨iter,back,now⟩ same r step
  dsimp only at same step
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body at step
  obtain ⟨⟨o,_,_⟩,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact same
  | some p =>
    simp only [uncurry] at step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    cases ok_inj step; exact same

end

/-- What the rows add to the references that wait: nothing where the member is already loaded. -/
inductive Added (live : Slice Bool) (head : Nat) : List Row → List ScanTurn.Spot → Prop
  | nil : Added live head [] []
  | loaded {rows l} {row : Row} {m : Std.Usize} : Added live head rows l → row.1.target = ok m → live.val[m.val]? = some true →
      Added live head (rows ++ [row]) l
  | waits {rows l} {row : Row} {m : Std.Usize} : Added live head rows l → row.1.target = ok m → live.val[m.val]? = some false →
      Added live head (rows ++ [row]) (l ++ [⟨head + rows.length,m.val,row.2.1,row.2.2⟩])

theorem Added.short {live : Slice Bool} {head : Nat} {rows l} (h : Added live head rows l) : l.length ≤ rows.length := by
  induction h <;> simp at * <;> omega

theorem index_found {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y found
    cases ok_inj h
    simpa using found

theorem wait_exact {live : Slice Bool} {w w' : Waiting} {passed passed'} {at_ : Visit × Std.U32} {m i : Std.Usize}
    (run : bald_resolve_extract_drain.wait (σ := σ) w passed live at_ m i = ok (w',passed')) :
    (live.val[m.val]? = some true ∧ w' = w) ∨ (live.val[m.val]? = some false ∧ w.push at_ m i = ok w') := by
  unfold bald_resolve_extract_drain.wait at run
  simp only [uncurry] at run
  obtain ⟨b,h1,run⟩ := bound run
  have found := index_found h1
  cases b with
  | true =>
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run
    exact .inl ⟨found,rfl⟩
  | false =>
    obtain ⟨_,h2,run⟩ := bound run
    cases ok_inj run
    exact .inr ⟨found,h2⟩

open ScanTurn in
/-- The queue then holds these too. -/
theorem added_exact {o : ScanOrder} {live : Slice Bool} {head : Nat} {w w' : Waiting} {spots : List Spot} {rows : List Row}
    (queued : Queued (σ := σ) live head w rows w') (held : Held o w spots) (few : spots.length ≤ head) (room : head + rows.length ≤ Usize.max)
    (small : head + rows.length ≤ 2^32)
    (right : ∀ row ∈ rows, ∀ m, row.1.target = ok m → m.val < 2^32 ∧ m.val < o.rank.val.length ∧ To o row.2.1 m.val) :
    ∃ l, Added live head rows l ∧ Held o w' (l ++ spots) := by
  induction queued with
  | nil => exact ⟨[],.nil,held⟩
  | @snoc rows w1 w2 _ _ row m i _ target at_ run ih =>
    rw [List.length_append,List.length_singleton] at room small
    obtain ⟨l,added,held'⟩ := ih (by omega) (by omega) fun r mr => right r (by simp [mr])
    have short := added.short
    rcases wait_exact run with ⟨yes,rfl⟩ | ⟨no,push⟩
    · exact ⟨l,.loaded added target yes,held'⟩
    · obtain ⟨m1,m2,m3⟩ := right row (by simp) m target
      have := push_spot held' row.2.1 row.2.2 m i m1 (by omega) m2 m3 (by rw [List.length_append]; omega) push
      refine ⟨_,.waits added target no,⟨this.good,this.same.trans ?_,fun x mx => this.fits x ?_⟩⟩
      · rw [at_]
        refine List.Perm.map _ ?_
        rw [List.append_assoc]
        exact List.perm_middle.symm
      · rw [at_]
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mx ⊢
        tauto

#print axioms waits_exact
#print axioms waits_names
#print axioms added_exact
end ScanWait

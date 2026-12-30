import PeScanPop

/-! **Bald's walk for GNU ld** (`extend_with_retry`) loads the members that the scan loads, in the same order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_scan
open PeScan (World Now Named Key Look Held Next Past Firsts)
namespace PeScanRust
set_option linter.unusedSimpArgs false
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {F S D C R A : Type} {li : core.ops.function.FnMut F ((Std.Usize × Std.U64) × Std.Usize × bald_archive_extract.Frontier) (core.result.Result S anyhow.Error)}
  {si : bald_archive_extract.SymbolIds S} {di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64))}
  {ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64} {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
  {ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
variable {x : Answers} {w : World} {when_ : Nat → Look} {s0 : Now} {log : F → List PeScan.Member}

/-- The loader says what the file defines and asks for, and notes that it was loaded. -/
def Loads (w : World) (log : F → List PeScan.Member) (li : core.ops.function.FnMut F ((Std.Usize × Std.U64) × Std.Usize × bald_archive_extract.Frontier) (core.result.Result S anyhow.Error))
    (si : bald_archive_extract.SymbolIds S) : Prop :=
  ∀ l m id f y l', li.call_mut l (m,id,f) = ok (.Ok y,l') → log l' = log l ++ [plain m] ∧
    ∀ ds us, si.defined y = ok ds → si.undefined y = ok us → names ds.val = w.defines (log l) (plain m) ∧ names us.val = w.needs (log l) (plain m)

/-- What is given to the walk. -/
structure Given (x : Answers) (w : World) (when_ : Nat → Look) (s0 : Now) (log : F → List PeScan.Member) (li : core.ops.function.FnMut F ((Std.Usize × Std.U64) × Std.Usize × bald_archive_extract.Frontier) (core.result.Result S anyhow.Error))
    (si : bald_archive_extract.SymbolIds S) (di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64)))
    (ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64) (ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64)))
    (ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))) : Prop where
  fine : w.Fine
  firsts : Firsts w s0 when_
  right : Right x w when_ ri
  answers : x.Of di ci
  after : ∀ a id m o a', ai.call_mut a (id,m) = ok (o,a') → o = x.after id m
  loads : Loads w log li si

/-- The state of the loop. -/
abbrev Turn (F D C R A : Type) := bald_archive_extract.IdState × events.Reads × D × F × C × R × A × bald_archive_extract.member_order.ScheduledMembers

/-- What holds between two turns, unless there are too many members for the counters. -/
def Between (x : Answers) (w : World) (when_ : Nat → Look) (s0 : Now) (log : F → List PeScan.Member) (y : Turn F D C R A) : Prop :=
  2 * y.2.2.2.2.2.2.2.pulled.keys.length + 3 < 2^64 → ∃ now last, Inv x w when_ s0 log y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.2.2.2 now last

theorem member_eq (x y : Std.Usize × Std.U64) :
    (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64).partialEqInst.eq x y = ok (decide (x = y)) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [core.tuple.PartialEqPair.eq]
  by_cases e : a = c <;> by_cases f : b = d <;> simp [e,f]

theorem insert_ok {s t : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {m : Std.Usize × Std.U64} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64) s m = ok (b,t)) :
    (b = true ∧ m ∉ s.keys ∧ (∀ p, p ∈ t.keys ↔ p = m ∨ p ∈ s.keys) ∧ t.keys.length = s.keys.length + 1) ∨ (b = false ∧ m ∈ s.keys ∧ t = s) := by
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => member_eq y m] at h
  obtain ⟨one,rfl⟩ := Prod.mk.inj (same h)
  by_cases old : m ∈ s.keys
  · exact .inr ⟨by rw [← one]; simpa using old,old,by rw [ite_eq_left old]⟩
  · refine .inl ⟨by rw [← one]; simpa using old,old,?_,?_⟩ <;> rw [ite_eq_right old] <;> simp

theorem down_last {v : List Said} (down : Down v) {l p} (e : v = l ++ [p]) : ∀ q ∈ v, p.1.val ≤ q.1.val := by
  subst e
  intro q hq
  rcases List.mem_append.mp hq with m | m
  · exact (List.pairwise_append.mp down).2.2 q m p (by simp)
  · cases List.mem_singleton.mp m; exact Nat.le_refl _

/-- The first visit in which something is read. -/
theorem first_read {d f : alloc.vec.Vec Said} (down : Down d.val) (down' : Down f.val) {o : Option Std.U64}
    (h : (match (alloc.vec.Vec.deref d).val.getLast? with
      | none => match (alloc.vec.Vec.deref f).val.getLast? with
        | none => ok none
        | some reference => ok (some reference.1)
      | some definition => do
        let i ← match (alloc.vec.Vec.deref f).val.getLast? with
          | none => ok definition.1
          | some reference => ok (core.cmp.impls.OrdU64.min definition.1 reference.1)
        ok (some i)) = ok o) :
    (o = none → d.val = [] ∧ f.val = []) ∧ ∀ e, o = some e → (∀ p ∈ d.val, e.val ≤ p.1.val) ∧ ∀ p ∈ f.val, e.val ≤ p.1.val := by
  have ed : (alloc.vec.Vec.deref d).val = d.val := by simp [alloc.vec.Vec.deref]
  have ef : (alloc.vec.Vec.deref f).val = f.val := by simp [alloc.vec.Vec.deref]
  rw [ed,ef] at h
  obtain ⟨dn,ds⟩ := last_ok d.val
  obtain ⟨fn,fs⟩ := last_ok f.val
  cases a : d.val.getLast? with
  | none =>
    cases b : f.val.getLast? with
    | none => rw [a,b] at h; cases same h; exact ⟨fun _ => ⟨dn a,fn b⟩,nofun⟩
    | some p =>
      rw [a,b] at h; cases same h
      obtain ⟨l,e⟩ := fs p b
      exact ⟨nofun,fun _ i => by cases i; exact ⟨by rw [dn a]; simp,down_last down' e⟩⟩
  | some p =>
    obtain ⟨l,e⟩ := ds p a
    have low := down_last down e
    cases b : f.val.getLast? with
    | none => rw [a,b] at h; obtain ⟨_,i,h⟩ := bind_ok.mp h; cases same i; cases same h; exact ⟨nofun,fun _ i => by cases i; exact ⟨low,by rw [fn b]; simp⟩⟩
    | some q =>
      rw [a,b] at h; obtain ⟨_,i,h⟩ := bind_ok.mp h; cases same i; cases same h
      obtain ⟨l',e'⟩ := fs q b
      have low' := down_last down' e'
      refine ⟨nofun,fun _ i => ?_⟩
      cases i
      rw [min_u64]
      exact ⟨fun p' m => by have := low p' m; omega,fun p' m => by have := low' p' m; omega⟩

/-- Files are read next if no entry waits for an earlier visit. -/
theorem filter_ok {m : bald_archive_extract.member_order.ScheduledMembers} (good : Good m) {next turn : Option Std.U64}
    (h : core.option.Option.filter (walk.extend_with_retry.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool li si di ci ri ai) next m = ok turn) :
    (∀ e, turn = some e → next = some e ∧ ∀ a ∈ waits m, e.val ≤ a.1.val) ∧ (turn = none → ∀ e, next = some e → ∃ a ∈ waits m, a.1.val < e.val) := by
  cases next with
  | none => cases same h; exact ⟨nofun,fun _ => nofun⟩
  | some e =>
    obtain ⟨b,test,h⟩ := bind_ok.mp h
    obtain ⟨o,ev,test⟩ := bind_ok.mp test
    obtain ⟨none_,some_⟩ := next_event_ok good ev
    cases o with
    | none =>
      cases same test; cases same h
      exact ⟨fun _ i => by cases i; exact ⟨rfl,by rw [none_ rfl]; simp⟩,nofun⟩
    | some v =>
      have test : b = decide (e.val ≤ v.val) := (same test).symm
      have ⟨low,a,ma,at_⟩ := some_ v rfl
      cases b with
      | true =>
        cases same h
        refine ⟨fun _ i => ?_,nofun⟩
        cases i
        have test : e.val ≤ v.val := by simpa using test
        exact ⟨rfl,fun a m => by have := low a m; omega⟩
      | false =>
        cases same h
        refine ⟨nofun,fun _ _ i => ?_⟩
        cases i
        have test : v.val < e.val := by simpa using test
        exact ⟨a,ma,by omega⟩

/-- What the walk returns if it ends. -/
abbrev Ended := bald_archive_extract.IdState × bald_archive_extract.member_order.ScheduledMembers × Option (core.result.Result (std.collections.hash.set.HashSet (Std.Usize × Std.U64) × bald_archive_extract.IdState) anyhow.Error)

/-- If an entry comes next, files without names of their own are passed over, and the others wait for a later visit. -/
theorem ready_ok (g : Given x w when_ s0 log li si di ci ri ai) {st r l m now last} (inv : Inv x w when_ s0 log st r l m now last) {next : Option Std.U64}
    (none_ : next = none → r.definitions.val = [] ∧ r.references.val = [])
    (some_ : ∀ v, next = some v → (∀ p ∈ r.definitions.val, v.val ≤ p.1.val) ∧ ∀ p ∈ r.references.val, v.val ≤ p.1.val)
    (waits_ : ∀ v, next = some v → ∃ a ∈ waits m, a.1.val < v.val) {e : Entry} {n : bald_archive_extract.member_order.ScheduledMembers}
    (perm : (waits m).Perm (e :: waits n)) (first : ∀ e' ∈ waits n, ¬Below e' e) :
    ∃ now' last', Inv x w when_ s0 log st r l m now' last' ∧ ∀ f, w.named[now'.read]? = some f → e.1.val < f.event := by
  have low : ∀ a ∈ waits m, e.1.val ≤ a.1.val := by
    intro a ma
    rcases List.mem_cons.mp (perm.mem_iff.mp ma) with rfl | ma
    · exact Nat.le_refl _
    · have := first a ma; unfold Below at this; omega
  have far : (∀ p ∈ r.definitions.val, e.1.val < p.1.val) ∧ ∀ p ∈ r.references.val, e.1.val < p.1.val := by
    cases next with
    | none => rw [(none_ rfl).1,(none_ rfl).2]; simp
    | some v =>
      obtain ⟨a,ma,lt⟩ := waits_ v rfl
      have := low a ma
      exact ⟨fun p mp => by have := (some_ v rfl).1 p mp; omega,fun p mp => by have := (some_ v rfl).2 p mp; omega⟩
  obtain ⟨now',last',inv',_,files⟩ := inv.skip g.fine g.firsts g.right e.1.val far.1 far.2 low
  exact ⟨now',last',inv',files⟩

theorem Asked.bits {s s' t : bald_archive_extract.IdState} {ids : List Std.Usize} (same_ : s'.bits = s.bits) (h : Asked s' t ids) : Asked s t ids :=
  ⟨fun a => (h.defined a).trans (by unfold isDefined; rw [same_]),fun a => (h.asked a).trans (by unfold isAsked; rw [same_])⟩

theorem Placed.bits {s s' : bald_archive_extract.IdState} {ids : List Std.Usize} {at_ found} {new : List Entry} (same_ : s'.bits = s.bits) (h : Placed s' ids at_ found new) :
    Placed s ids at_ found new := by
  have e (id) : Fresh s' ids id ↔ Fresh s ids id := by unfold Fresh isAsked isDefined; rw [same_]
  exact ⟨fun id f => h.all id ((e id).mpr f),fun a m => by obtain ⟨id,f,k⟩ := h.just a m; exact ⟨id,(e id).mp f,k⟩⟩

theorem copied_ok {s t : bald_archive_extract.IdState} {ds : Slice Std.Usize} {u}
    (h : bald_archive_extract.IdState.add_definitions (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorCopied
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.marker.CopyUsize)) s ⟨⟨ds,0⟩⟩ = ok (.Ok u,t)) : Marked s.bits.val t.bits.val (names ds.val) := by
  unfold bald_archive_extract.IdState.add_definitions at h
  obtain ⟨i,into,h⟩ := bind_ok.mp h
  cases same into
  simpa [left] using definitions_ok gives_copied h

/-- **One turn.** -/
theorem turn_ok (wide : System.Platform.numBits = 64) (g : Given x w when_ s0 log li si di ci ri ai) {st r d l c f a m} {out : ControlFlow (Turn F D C R A) Ended}
    (h : walk.extend_with_retry_loop0.body li si di ci ri ai st r d l c f a m = ok out) (inv : Between x w when_ s0 log (st,r,d,l,c,f,a,m)) :
    match out with
    | .cont y => Between x w when_ s0 log y
    | .done y => (∃ e, y.2.2 = some (.Err e)) ∨ y.2.2 = none ∧ (2 * y.2.1.pulled.keys.length + 3 < 2^64 → ∃ now last l, Inv x w when_ s0 log y.1 r l y.2.1 now last ∧ waits y.2.1 = [] ∧ r.definitions.val = [] ∧ r.references.val = []) := by
  unfold walk.extend_with_retry_loop0.body at h
  obtain ⟨o,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨o1,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨next,least,h⟩ := bind_ok.mp h
  obtain ⟨turn,filter,h⟩ := bind_ok.mp h
  cases turn with
  | some event =>
    obtain ⟨first,cut,h⟩ := bind_ok.mp h
    obtain ⟨⟨dd,v⟩,drain,h⟩ := bind_ok.mp h
    obtain ⟨mp,map,h⟩ := bind_ok.mp h
    cases same map
    obtain ⟨⟨r1,su⟩,add,h⟩ := bind_ok.mp h
    cases r1 with
    | Err e =>
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      obtain ⟨r2,b,h⟩ := bind_ok.mp h
      cases same h
      left
      cases r2 with
      | Err e => exact ⟨e,rfl⟩
      | Ok y => exact absurd rfl (residual_err b rfl y)
    | Ok u =>
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      obtain ⟨roots,b,h⟩ := bind_ok.mp h
      cases same b
      obtain ⟨⟨r2,n,sv,d',c',⟨v1,ev⟩⟩,ask,h⟩ := bind_ok.mp h
      cases r2 with
      | Err e =>
        obtain ⟨_,b,h⟩ := bind_ok.mp h
        cases same b
        obtain ⟨r2,b,h⟩ := bind_ok.mp h
        cases same h
        left
        cases r2 with
        | Err e => exact ⟨e,rfl⟩
        | Ok y => exact absurd rfl (residual_err b rfl y)
      | Ok u =>
        obtain ⟨_,b,h⟩ := bind_ok.mp h
        cases same b
        cases same h
        intro small
        obtain ⟨now,last,inv⟩ := inv (by rw [← add_roots_pulled ask]; exact small)
        obtain ⟨i,ids,new,into,ends_,asked_,news,perm,good,pulled⟩ := add_roots_ok x g.answers inv.good ask
        cases same into
        obtain ⟨refs,no⟩ := said_ok ends_
        obtain ⟨all,dl,dr,marked⟩ := defines_ok inv.lists.definitions cut drain add
        obtain ⟨_,some_⟩ := first_read inv.lists.definitions inv.lists.references least
        obtain ⟨is,low⟩ := (filter_ok inv.good filter).1 event rfl
        obtain ⟨_,lowr⟩ := some_ event is
        have ids_ : ((ids.map (event,·)).reverse).reverse.map (·.2) = ids := by simp
        have later : ∀ p ∈ v1.val, event.val < p.1.val := by
          intro p mp
          have down := inv.lists.references
          rw [refs] at down
          have down := (List.pairwise_append.mp down).1
          obtain ⟨none_,last_⟩ := last_ok v1.val
          cases a : v1.val.getLast? with
          | none => rw [none_ a] at mp; cases mp
          | some y =>
            obtain ⟨l,ey⟩ := last_ y a
            have below := down_last down ey p mp
            have := lowr y (by rw [refs,ey]; simp)
            have : y.1.val ≠ event.val := fun e => no l y ey (UScalar.eq_of_val_eq e)
            omega
        have now_ : ∀ p ∈ (ids.map (event,·)).reverse, p.1.val = event.val := by
          intro p mp
          obtain ⟨id,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mp); rfl
        obtain ⟨now',last',inv',_⟩ := read_ok g.fine g.firsts g.right inv event.val (rest := {definitions := v, references := v1}) all refs dl dr
          later (fun p mp => Nat.le_of_eq (now_ p mp)) low (fun p mp => Nat.le_of_eq (now_ p mp).symm) marked (by rw [ids_]; exact asked_) (by rw [ids_]; exact news) perm good pulled
        exact ⟨now',last',inv'⟩
  | none =>
    obtain ⟨o3,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨b,which,h⟩ := bind_ok.mp h
    obtain ⟨⟨bh,v,entry⟩,take_,h⟩ := bind_ok.mp h
    cases entry with
    | none =>
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      cases same h
      right
      refine ⟨rfl,fun small => ?_⟩
      obtain ⟨now,last,inv⟩ := inv small
      obtain ⟨none_,_⟩ := pop_ok inv.good which take_ {m with queue := bh, roots := v} rfl rfl
      obtain ⟨empty,empty'⟩ := none_ rfl
      have left_ : next = none := by
        cases n : next with
        | none => rfl
        | some ev =>
          obtain ⟨a,ma,_⟩ := (filter_ok inv.good filter).2 rfl ev n
          rw [empty] at ma; cases ma
      have reads := (first_read inv.lists.definitions inv.lists.references least).1 left_
      have parts := List.append_eq_nil_iff.mp empty'
      dsimp only at parts
      refine ⟨now,last,l,⟨inv.defined,inv.asked,⟨?_,?_⟩,inv.pulled,inv.count,inv.log,inv.lists,?_,by rw [empty']; simp,by rw [empty']; simp⟩,empty',reads.1,reads.2⟩
      · dsimp only; rw [parts.1]; exact .nil
      · dsimp only; rw [parts.2]; exact .nil
      · have := inv.held
        rw [empty] at this
        rw [empty']; exact this
    | some e =>
      obtain ⟨event,pass,archive,offset,id⟩ := e
      obtain ⟨b1,known,h⟩ := bind_ok.mp h
      have known : b1 = isDefined st id.val := is_defined_ok known
      have prepare {now last} (inv : Inv x w when_ s0 log st r l m now last) :
          (waits m).Perm ((event,pass,archive,offset,id) :: waits {m with queue := bh, roots := v}) ∧ Good {m with queue := bh, roots := v} ∧
            (∀ e' ∈ waits {m with queue := bh, roots := v}, ¬Below e' (event,pass,archive,offset,id)) ∧
              ∃ now' last', Inv x w when_ s0 log st r l m now' last' ∧ ∀ f, w.named[now'.read]? = some f → event.val < f.event := by
        obtain ⟨perm,good,first⟩ := (pop_ok inv.good which take_ {m with queue := bh, roots := v} rfl rfl).2 _ rfl
        obtain ⟨none_,some_⟩ := first_read inv.lists.definitions inv.lists.references least
        exact ⟨perm,good,first,ready_ok g inv none_ some_ (fun ev n => (filter_ok inv.good filter).2 rfl ev n) perm first⟩
      cases b1 with
      | true =>
        obtain ⟨_,b,h⟩ := bind_ok.mp h
        cases same b
        cases same h
        intro small
        obtain ⟨now,last,inv⟩ := inv small
        obtain ⟨perm,good,_,_⟩ := prepare inv
        exact ⟨now,last,inv.gone perm good rfl known.symm⟩
      | false =>
        obtain ⟨⟨fresh,hs⟩,insert,h⟩ := bind_ok.mp h
        rcases insert_ok insert with ⟨rfl,new,keys,count⟩ | ⟨rfl,old,rfl⟩
        · obtain ⟨fr,b,h⟩ := bind_ok.mp h
          obtain ⟨fr1,b',h⟩ := bind_ok.mp h
          obtain ⟨⟨r1,l1⟩,load,h⟩ := bind_ok.mp h
          cases r1 with
          | Err e =>
            obtain ⟨_,b,h⟩ := bind_ok.mp h
            cases same b
            obtain ⟨r2,b,h⟩ := bind_ok.mp h
            cases r2 with
            | Ok y => exact absurd rfl (residual_err b rfl y)
            | Err e =>
              obtain ⟨_,b,h⟩ := bind_ok.mp h
              cases same b
              obtain ⟨r3,b,h⟩ := bind_ok.mp h
              cases same h
              left
              cases r3 with
              | Err e => exact ⟨e,rfl⟩
              | Ok y => exact absurd rfl (residual_err b rfl y)
          | Ok y =>
            obtain ⟨_,b,h⟩ := bind_ok.mp h
            cases same b
            obtain ⟨ds,defs,h⟩ := bind_ok.mp h
            obtain ⟨it,b,h⟩ := bind_ok.mp h
            cases same b
            obtain ⟨cp,b,h⟩ := bind_ok.mp h
            cases same b
            obtain ⟨⟨r2,su⟩,add,h⟩ := bind_ok.mp h
            cases r2 with
            | Err e =>
              obtain ⟨_,b,h⟩ := bind_ok.mp h
              cases same b
              obtain ⟨r2,b,h⟩ := bind_ok.mp h
              cases r2 with
              | Ok y => exact absurd rfl (residual_err b rfl y)
              | Err e =>
                obtain ⟨_,b,h⟩ := bind_ok.mp h
                cases same b
                obtain ⟨r3,b,h⟩ := bind_ok.mp h
                cases same h
                left
                cases r3 with
                | Err e => exact ⟨e,rfl⟩
                | Ok y => exact absurd rfl (residual_err b rfl y)
            | Ok u =>
              obtain ⟨_,b,h⟩ := bind_ok.mp h
              cases same b
              obtain ⟨b2,known2,h⟩ := bind_ok.mp h
              have known2 : b2 = isDefined su id.val := is_defined_ok known2
              obtain ⟨⟨f1,n,sv,c1⟩,maybe,h⟩ := bind_ok.mp h
              obtain ⟨us,needs,h⟩ := bind_ok.mp h
              obtain ⟨it,b,h⟩ := bind_ok.mp h
              cases same b
              obtain ⟨⟨a1,r3,q,t,d1,c2,early⟩,loop_,h⟩ := bind_ok.mp h
              obtain ⟨r4,whole,h⟩ := bind_ok.mp h
              have kept : q.pulled = hs := by
                refine (member_loop_pulled (m := (archive,offset)) loop_).trans ?_
                cases b2 with
                | true => cases same maybe; rfl
                | false =>
                  obtain ⟨_,again_,e⟩ := bind_ok.mp maybe
                  cases same e
                  exact retry_pulled again_
              -- The state after a member whose names are all taken.
              have done_ (small : 2 * q.pulled.keys.length + 3 < 2^64) (fine : early = true → ∃ v, r3 = .Ok v) : early = false ∧ ∃ now last, Inv x w when_ s0 log t r l1 q now last := by
                rw [kept,count] at small
                obtain ⟨now,last,inv⟩ := inv (by dsimp only; omega)
                obtain ⟨perm,good,first,now',last',inv',files⟩ := prepare inv
                have few := (inv'.few _ (perm.mem_iff.mpr List.mem_cons_self)).1
                rw [inv'.count] at small
                have few : pass.val + 1 < 2^64 := by dsimp only at few; omega
                obtain ⟨noted,names_⟩ := g.loads _ _ _ _ _ _ load
                obtain ⟨defines,asks_⟩ := names_ _ _ defs needs
                rw [inv'.log] at defines asks_ noted
                have marked : Marked st.bits.val su.bits.val (names ds.val) := by
                  exact copied_ok add
                have perm : (waits m).Perm ((event,pass,archive,offset,id) :: waits {m with queue := bh, roots := v, pulled := hs}) := perm
                have ready : Good {m with queue := bh, roots := v, pulled := hs} := ⟨good.heap,good.roots⟩
                cases b2 with
                | true =>
                  cases same maybe
                  obtain ⟨late,es,ask,placed,good',perm',_⟩ := member_loop_ok x g.answers g.after wide few (m := (archive,offset)) ready loop_ fine
                  exact ⟨late,inv'.load (e := (event,pass,archive,offset,id)) (retried := []) g.fine g.firsts g.right perm good' first files (by rw [kept]; exact keys) (by rw [kept]; exact count) known.symm new
                    defines asks_ noted marked ask placed (by simpa using perm') (.inl ⟨known2.symm,rfl⟩)⟩
                | false =>
                  obtain ⟨⟨n1,t1,f2,c3⟩,again_,e⟩ := bind_ok.mp maybe
                  cases same e
                  obtain ⟨o,re,ran,bits_,_,good2,perm2,is⟩ := retry_ok x g.answers wide few ready again_
                  obtain ⟨late,es,ask,placed,good',perm',_⟩ := member_loop_ok x g.answers g.after wide few (m := (archive,offset)) good2 loop_ fine
                  exact ⟨late,inv'.load (e := (event,pass,archive,offset,id)) (retried := re) g.fine g.firsts g.right perm good' first files (by rw [kept]; exact keys) (by rw [kept]; exact count) known.symm new
                    defines asks_ noted marked (ask.bits bits_) (placed.bits bits_) (perm'.trans (perm2.append_right _)) (.inr ⟨known2.symm,_,_,o,ran,is⟩)⟩
              cases r4 with
              | Err e =>
                obtain ⟨_,b,h⟩ := bind_ok.mp h
                cases same b
                obtain ⟨r5,b,h⟩ := bind_ok.mp h
                cases same h
                left
                cases r5 with
                | Err e => exact ⟨e,rfl⟩
                | Ok y => exact absurd rfl (residual_err b rfl y)
              | Ok val =>
                obtain ⟨_,b,h⟩ := bind_ok.mp h
                cases same b
                have fine : early = true → ∃ v, r3 = .Ok v := fun e => by
                  subst e; exact ⟨val,same whole⟩
                have yes (small : 2 * q.pulled.keys.length + 3 < 2^64) : val = true := by
                  obtain ⟨rfl,_⟩ := done_ small fine
                  cases same whole; rfl
                cases val with
                | true => cases same h; exact fun small => (done_ small fine).2
                | false =>
                  cases same h
                  exact .inr ⟨rfl,fun small => absurd (yes small) (by simp)⟩
        · obtain ⟨⟨f1,n,t,c1⟩,again_,h⟩ := bind_ok.mp h
          obtain ⟨_,b,h⟩ := bind_ok.mp h
          cases same b
          cases same h
          obtain ⟨⟨n1,t1,f2,c2⟩,again_,e⟩ := bind_ok.mp again_
          cases same e
          intro small
          have kept : n.pulled = m.pulled := (retry_pulled again_).trans rfl
          obtain ⟨now,last,inv⟩ := inv (by rw [← kept]; exact small)
          obtain ⟨perm,good,_,_⟩ := prepare inv
          have me := perm.mem_iff.mpr List.mem_cons_self
          have few := (inv.few _ me).1
          have small : 2 * n.pulled.keys.length + 3 < 2^64 := small
          rw [kept,inv.count] at small
          obtain ⟨o,new,ran,bits_,pulled,good',perm',is⟩ := retry_ok x g.answers wide (by dsimp only at few; omega) good again_
          exact ⟨now,last,inv.again g.fine g.right perm good' (pulled.trans rfl) known.symm old bits_ ran perm' is⟩

theorem last_visit : ∀ (l : List Nat) (n : Nat), ∀ e ∈ l, e ≤ l.foldl max n
  | [], _ => by simp
  | a::l, n => by
    have up : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl max n := fun l => by
      induction l with
      | nil => exact fun n => Nat.le_refl n
      | cons b l ih => exact fun n => Nat.le_trans (Nat.le_max_left n b) (ih (max n b))
    intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_trans (Nat.le_max_right n e) (up l _)
    · exact last_visit l _ e m

/-- **Bald's walk for GNU ld.** If it ends without an error, it has loaded the members that the scan loads. `u` is where the scan ends. -/
theorem walk_ok (wide : System.Platform.numBits = 64) (g : Given x w when_ s0 log li si di ci ri ai) {st t : bald_archive_extract.IdState} {r d l c f a} {hs : std.collections.hash.set.HashSet (Std.Usize × Std.U64)}
    (h : walk.extend_with_retry li si di ci ri ai st r d l c f a = ok (.Ok (hs,t))) (defined : ∀ n, isDefined st n = s0.defined n) (asked : ∀ n, isAsked st n = s0.asked n) (none_ : ∀ n, ¬s0.open_ n)
    (read : s0.read = 0) (loaded : s0.loaded = []) (noted : log l = []) (lists : Lists w s0 r) (few : 2 * hs.keys.length + 3 < 2^64) :
    ∃ ms u l', PeScan.Passes (PeScan.search w) w.at_ (fun _ => True) s0 ms u ∧ u.loaded = ms.filterMap Sum.getLeft? ∧ (∀ m, m ∈ hs.keys ↔ plain m ∈ u.loaded) ∧ log l' = u.loaded ∧
      (∀ n, isDefined t n = u.defined n) ∧ ∀ n, isAsked t n = u.asked n := by
  unfold walk.extend_with_retry at h
  obtain ⟨b,_,h⟩ := bind_ok.mp h
  obtain ⟨b1,_,h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
  · obtain ⟨m,new,h⟩ := bind_ok.mp h
    obtain ⟨⟨t1,n,o⟩,loop_,h⟩ := bind_ok.mp h
    have empty : (m.queue : List Entry) = [] ∧ m.roots.val = [] ∧ m.pulled.keys = [] := by
      unfold bald_archive_extract.member_order.ScheduledMembers.Insts.CoreDefaultDefault.default at new
      obtain ⟨_,a,new⟩ := bind_ok.mp new
      cases same a
      obtain ⟨_,a,new⟩ := bind_ok.mp new
      cases same a
      obtain ⟨_,a,new⟩ := bind_ok.mp new
      cases same a
      obtain ⟨_,a,new⟩ := bind_ok.mp new
      cases same a
      cases same new
      exact ⟨rfl,rfl,rfl⟩
    have start : Between x w when_ s0 log (st,r,d,l,c,f,a,m) := fun _ => by
      have e : waits m = [] := by unfold waits; rw [empty.1,empty.2.1]; rfl
      refine ⟨s0,none,defined,asked,⟨by rw [empty.1]; exact .nil,by rw [empty.2.1]; exact .nil⟩,fun p => ?_,?_,?_,lists,?_,?_,?_⟩
      · dsimp only; rw [empty.2.2,loaded]; simp
      · dsimp only; rw [empty.2.2,loaded]; rfl
      · dsimp only; rw [noted,loaded]
      · dsimp only; rw [e]; exact .start read none_
      · dsimp only; rw [e]; simp
      · dsimp only; rw [e]; simp
    unfold walk.extend_with_retry_loop0 at loop_
    have ended := PartialLoop.returns_any (Between x w when_ s0 log)
      (fun y : Ended => (∃ e, y.2.2 = some (.Err e)) ∨ y.2.2 = none ∧ (2 * y.2.1.pulled.keys.length + 3 < 2^64 →
        ∃ now last l r, Inv x w when_ s0 log y.1 r l y.2.1 now last ∧ waits y.2.1 = [] ∧ r.definitions.val = [] ∧ r.references.val = []))
      (fun ⟨st,r,d,l,c,f,a,m⟩ out inv one => by
        have := turn_ok wide g one inv
        cases out with
        | cont y => exact this
        | done y => exact this.imp id fun ⟨a,b⟩ => ⟨a,fun s => by obtain ⟨now,last,l,i⟩ := b s; exact ⟨now,last,l,_,i⟩⟩) start loop_
    rcases ended with ⟨e,is⟩ | ⟨is,ended⟩
    · dsimp only at is
      subst is
      cases same h
    · dsimp only at is
      subst is
      obtain ⟨p,into,h⟩ := bind_ok.mp h
      cases same into
      cases same h
      obtain ⟨now,last,l',r',inv,e,re,rf⟩ := ended few
      -- The files that are left have no names.
      let top := (w.named.map (·.event)).foldl max 0
      have high : ∀ f ∈ w.named, f.event ≤ top := fun f mf => last_visit _ 0 _ (List.mem_map.mpr ⟨f,mf,rfl⟩)
      obtain ⟨u,last',inv',same_,past⟩ := inv.skip g.fine g.firsts g.right top (by rw [re]; simp) (by rw [rf]; simp) (by rw [e]; simp)
      have all : u.read = w.named.length := by
        refine Nat.le_antisymm inv'.held.inside (Nat.le_of_not_lt fun lt => ?_)
        have := past _ (List.getElem?_eq_getElem lt)
        have := high _ (List.getElem_mem lt)
        omega
      have held := inv'.held
      rw [e] at held
      obtain ⟨ms,passes,loaded'⟩ := held.done all
      exact ⟨ms,u,l',passes,by rw [loaded',loaded]; rfl,inv'.pulled,inv'.log,inv'.defined,inv'.asked⟩

#print axioms walk_ok
end PeScanRust

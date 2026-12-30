import ScanReplay
import ScanLate
import ScanFirst
import ScanRounds
import SeedRun

/-! The start of the scan. `wait_for_first_visits` gives each open reference of a named file its first turn after the one of the file
(`Seeds`). With the rounds of the loop, Bald then loads the members that the reference linker loads, in the same order. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Provides Shelf Place Lazy Due Item Replay Seeds Links Early Met demands)
namespace ScanStart
open DrainRun DrainStep ScanReplay
open ScanAsks (Named tab tab_mem)
open ScanLate (Line)
open GroupShadow (Shaded)
open AppendRows (bound ok_inj)
open ScanTurn (Spot Held)
open ScanVisits (Visit To due)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ProviderPick (number several label)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg told xs : List Object} {G : Shaded} {used : Object → Prop} {pl : Nat → Place}

/-- The first visit after the one in which file `j` was read. -/
theorem first_time (seat : Placing a start reg us place pl) {i j : Std.Usize} (hi : i.val < a.base.order.rank.val.length) (hj : j.val < a.base.order.rank.val.length)
    {v : Visit} (read : To a.base.order v j.val) (zero : v.pass.val = 0) (up : (pl j.val).unit ≤ (pl i.val).unit)
    (other : (pl j.val).unit = (pl i.val).unit → (pl j.val).shelf ≠ (pl i.val).shelf) :
    ∃ u, a.base.order.next_visit i v = ok u ∧ To a.base.order u i.val ∧
      due (wide a start reg us place).size u.pass.val 0 (pl i.val) = (pl j.val).time.next ((wide a start reg us place).size (pl i.val).unit) (pl i.val) := by
  have b := seat.placed
  generalize (wide a start reg us place).size = size at *
  obtain ⟨hr,ha⟩ := read
  have unit := b.unit i.val j.val hi hj
  have unit' := b.unit j.val i.val hj hi
  have shelf := b.shelf i.val j.val hi hj
  have shelf' := b.shelf j.val i.val hj hi
  have small := b.small i.val hi
  have small' := b.small j.val hj
  obtain ⟨u,run,at_,pass⟩ := ScanVisits.visit_exact b.same i hi v (by rw [hr]; omega) (by rw [zero]; scalar_tac)
  refine ⟨u,run,at_,?_⟩
  rw [hr,ha,zero] at pass
  unfold Due.next due Place.time
  dsimp only
  by_cases r : ScanVisits.rankOf a.base.order i.val = ScanVisits.rankOf a.base.order j.val
  · have us_ : (pl i.val).unit = (pl j.val).unit := by omega
    have differ := other us_.symm
    have sh := shelf r
    rw [ite_eq_left r] at pass
    rw [us_] at small ⊢
    generalize size (pl j.val).unit = z at *
    have wrap : ((pl i.val).shelf + z - (pl j.val).shelf % z) % z =
        if (pl i.val).shelf < (pl j.val).shelf then (pl i.val).shelf + z - (pl j.val).shelf else (pl i.val).shelf - (pl j.val).shelf := by
      rw [Nat.mod_eq_of_lt small']
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show (pl i.val).shelf + z - (pl j.val).shelf = ((pl i.val).shelf - (pl j.val).shelf) + z by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left rfl,wrap,Nat.mod_eq_of_lt small',ite_eq_right (fun e => differ e.symm),pass]
    simp only [sh]
    congr 1
    by_cases lt : (pl i.val).shelf < (pl j.val).shelf <;> simp only [lt,ite_true,ite_false] <;> omega
  · rw [ite_eq_right r] at pass
    rw [ite_eq_right (by omega),pass,Nat.zero_mul,Nat.zero_add]

/-- An open reference at place `n` of the queue. A named file makes it, and it is no reference to an archive that the scan has passed. -/
structure Seed (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (causes : List ScanFirst.Cause) (n : Nat) (q : Slot) : Prop where
  user : q.user ∈ reg
  out : q.user ∉ start
  ask : q.demand ∈ demands .gnu [q.user]
  hard : q.demand.ref.weak = false
  /-- No named file has the name before all archives with it, and none is read before the reference has its turn (`DsoShadows::hides`). -/
  open_ : ¬Early (wide a start reg us place) q.demand ∧ ¬Met (wide a start reg us place) ((wide a start reg us place).seed q.user q.demand) reg q.demand
  /-- The entry notes whether the file hides the reference (`l`). No shared library defines a name that a file hides. -/
  made : ∃ (i : Std.Usize) (f : bald_input_types.FileId) (spelt : Slice Std.U8) (e : Name) (l : Bool) (q0 : Entry), a.file i.val = some q.user ∧ a.entry q.demand.ref.key = some e ∧
    bald_resolve_extract_queue.QueueEntry.reference_from a.base e i = ok q0 ∧ q.entry = { q0 with «local» := l } ∧ (l = false ∨ SeedNeeds.Unshared a.base e) ∧ causes[n]? = some (spelt,.File f) ∧ bald_input_types.FileId.index f = ok i
  kept : q.entry.after_provider = true → q.entry.in_group = true

variable {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))}
  {lists : Lists (σ := σ)} {m : M} {rename : R} {definitions : Slice bald_resolve_extract_queue.ReadDefinition} {raise : Table → Member → Table → Prop}

/-- **The queue at the start of the loop.** Nothing is loaded, and no name has a provider. -/
theorem starts (c : Line a start us reg xs place) (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used) {t : Table} {flags : Slice Bool}
    (at_ : At a t told flags) {chosen0 : Chosen (σ := σ)} {scan0 scan1 : Scan (σ := σ)} {queue : alloc.vec.Vec Entry} {causes : AppendRows.Causes} {qs : List Slot} {head zero : Std.Usize}
    (none_ : ∀ n, ClaimStep.got chosen0 n = none) (clean : chosen0.walked.keys = []) (hg : chosen0.group_shadows = G) (hw : ScanScript.Plain chosen0.map_walk)
    (visits : ∃ vs, chosen0.visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, a.file i.val = some p → vs.val[i.val]? = some v → To a.base.order v i.val ∧ v.pass.val = 0)
    (slots : queue.val = qs.map Slot.entry) (each : ∀ n q, qs[n]? = some q → Seed a start reg us place causes.val n q)
    (cover : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early (wide a start reg us place) d → ¬Met (wide a start reg us place) ((wide a start reg us place).seed p d) reg d → a.entry d.ref.key ≠ none →
      (p ∈ start ∨ (place p).unit ≤ (place (chosen a p d)).unit) → ∃ q ∈ qs, q.user = p ∧ q.demand = d)
    (empty : Held a.base.order scan0.pending []) (fresh : ScanNames.Fine scan0.defined ∧ ∀ n, ¬ScanNames.Has scan0.defined n)
    (room : queue.val.length ≤ 2^32) (first_ : zero.val = 0) (last_ : head.val = queue.val.length)
    (run : bald_resolve_extract_drain.wait_for_first_visits t chosen0 queue.deref causes.deref flags scan0 zero = ok scan1) :
    ∃ l, Now a us start reg told place pl G t ⟨head,chosen0,queue,causes,flags,scan1⟩ reg l ∧
      Seeds (wide a start reg us place) (l.map (item a start reg us place pl)) := by
  obtain ⟨rows,rowEach,queued⟩ := ScanFirst.first_exact t chosen0 causes.deref run
  have defined_ := ScanFirst.first_names t chosen0 causes.deref run
  have whole : (queue.deref.val.drop zero.val).zipIdx zero.val = (qs.zipIdx 0).map (Prod.map Slot.entry id) := by
    rw [first_,List.drop_zero]
    rw [show queue.deref.val = queue.val by simp [alloc.vec.Vec.deref],slots,List.zipIdx_map]
  rw [whole,List.forall₂_map_left_iff] at rowEach
  obtain ⟨z,ez,er,both⟩ := forall_zip rowEach
  -- Every reference is as `reference_from` makes it.
  have seed : ∀ p ∈ z, p.1.1 ∈ qs ∧ Seed a start reg us place causes.val p.1.2 p.1.1 := by
    intro p mp
    have : p.1 ∈ qs.zipIdx 0 := by rw [ez]; exact List.mem_map_of_mem mp
    have h := List.mem_zipIdx_iff_getElem?.mp this
    exact ⟨List.mem_of_getElem? h,each _ _ h⟩
  -- A named file has no place in an archive.
  have picks {p : Object} (mp : p ∈ reg) (out : p ∉ start) {i : Std.Usize} (file : a.file i.val = some p) {d : Demand} {e} (entry : a.entry d.ref.key = some e) (m o)
      (run : a.base.pick e i = ok m) (ho : a.member (number m) = some o) : chosen a p d = o :=
    chosen_eq w.seated file entry run ho fun j ⟨⟨y,hy⟩,_⟩ => by
      cases Option.some.inj ((w.base.sub _ _ hy).symm.trans file)
      exact c.outside mp out ((w.seated.members p).mpr ⟨_,hy⟩) ⟨rfl,rfl⟩
  have made {n q} (s : Seed a start reg us place causes.val n q) : Stands a start place q ∧
      ((place (chosen a q.user q.demand)).Lt (place q.user) → q.entry.after_provider = true) ∧ (place q.user).unit ≤ (place (chosen a q.user q.demand)).unit := by
    obtain ⟨i,f,spelt,e,l,q0,file,entry,run,own,seen,_⟩ := s.made
    have kept := s.kept
    rw [own] at kept
    obtain ⟨q',run',st,late,up⟩ := SeedRun.reference_exact (start := start) w.seated w.base (c.plain _ (.inl s.user) _ s.ask) entry file s.out (picks s.user s.out file entry)
      (.inr ⟨_,run,kept⟩)
    cases ok_inj (run'.symm.trans run)
    have st := st l seen
    rw [← own] at st
    exact ⟨st,by rw [own]; exact late,up kept⟩
  have offers {n q} (s : Seed a start reg us place causes.val n q) : Provides q.demand.ref.key (chosen a q.user q.demand) := by
    obtain ⟨i,_,_,e,_,_,file,entry,_⟩ := s.made
    obtain ⟨m,o,run,ho,has,_⟩ := w.base.pick w.seated entry file
    rw [picks s.user s.out file entry m o run ho]
    exact has
  have time : ∀ p ∈ z, p.2 = Timed.row (p.1.1,p.2.2) ∧ Timed.item a start reg us place (p.1.1,p.2.2) =
        ⟨p.1.1.wait a,(wide a start reg us place).seed p.1.1.user p.1.1.demand⟩ ∧
      ∀ k, p.1.1.entry.target = ok k → k.val < a.base.order.rank.val.length ∧ To a.base.order p.2.2.1 k.val := by
    intro p mp
    obtain ⟨mq,s⟩ := seed p mp
    obtain ⟨st,_,up⟩ := made s
    obtain ⟨n,en,made_⟩ := both p mp
    change ScanFirst.first t chosen0 causes.deref n p.1.1.entry = ok p.2 at made_
    have en : n.val = p.1.2 := en
    unfold ScanFirst.first at made_
    obtain ⟨from_,h1,made_⟩ := bound made_
    obtain ⟨k,h2,made_⟩ := bound made_
    obtain ⟨u,h3,made_⟩ := bound made_
    cases p with | mk p1 p2 =>
    dsimp only at *
    cases ok_inj made_
    obtain ⟨j,f,spelt,e,_,_,file,entry,_,_,_,cause,index_⟩ := s.made
    obtain ⟨vs,hv,reads⟩ := visits
    have src := ScanFirst.source_exact (fun _ _ => ScanScript.source_plain hw) h1
    rw [show causes.deref.val[n.val]? = some (spelt,.File f) by rw [en]; simpa [alloc.vec.Vec.deref] using cause] at src
    obtain ⟨o,ho,src⟩ := src
    cases ok_inj (hv.symm.trans ho)
    obtain ⟨j',hj',src⟩ := src
    cases ok_inj (index_.symm.trans hj')
    obtain ⟨to_,pass0⟩ := reads j from_ _ file src
    obtain ⟨cc,hc,mem⟩ := st.provider
    obtain ⟨z1,hz,ez1⟩ := ProviderPick.index_exact cc
    have : p1.1.entry.target = ok z1 := by
      unfold bald_resolve_extract_queue.QueueEntry.target
      rw [hc]; simpa [lift,core.option.Option.unwrap_or] using hz
    cases ok_inj (this.symm.trans h2)
    rw [← ez1] at mem
    have fk := at_.sub _ _ mem
    have lowk := w.base.within _ _ fk
    have lowj := w.base.within _ _ file
    have lazy_ : Lazy us (chosen a p1.1.user p1.1.demand) := (w.seated.members _).mpr ⟨_,mem⟩
    obtain ⟨u',run',to',due_⟩ := first_time (start := start) (reg := reg) seat lowk lowj to_ pass0 (by rw [seat.file _ _ file,seat.file _ _ fk]; exact up)
      (by rw [seat.file _ _ file,seat.file _ _ fk]; exact c.differ s.user s.out lazy_)
    rw [at_.order] at h3
    cases ok_inj (run'.symm.trans h3)
    refine ⟨rfl,?_,fun k' hk' => ?_⟩
    · unfold Timed.item LinkResolve.Table.seed
      rw [seat.file _ _ file,seat.file _ _ fk] at due_
      rw [ite_eq_right (show p1.1.user ∉ (wide a start reg us place).start from s.out)]
      exact congrArg _ due_
    · cases ok_inj (h2.symm.trans hk')
      exact ⟨lowk,to'⟩
  have len : rows.length = queue.val.length := by
    rw [er,List.length_map,slots,List.length_map,← List.length_zipIdx (l := qs) (i := 0),ez,List.length_map]
  have right : ∀ row ∈ rows, ∀ k, row.1.target = ok k → k.val < 2^32 ∧ k.val < a.base.order.rank.val.length ∧ To a.base.order row.2.1 k.val := by
    intro row mr k hk
    rw [er] at mr
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mr
    obtain ⟨e,_,far⟩ := time p mp
    rw [e] at hk ⊢
    obtain ⟨b1,b2⟩ := far k hk
    exact ⟨Nat.lt_trans b1 seat.small,b1,b2⟩
  obtain ⟨spots,added,held⟩ := ScanWait.added_exact queued empty (by simp) (by rw [first_,len,Nat.zero_add]; exact queue.property) (by rw [first_,len,Nat.zero_add]; exact room) right
  have timed_ : rows = (z.map fun p => (p.1.1,p.2.2)).map Timed.row := by
    rw [er,List.map_map]
    exact List.map_congr_left fun p mp => (time p mp).1
  obtain ⟨l,idle,rfl,perm,loaded,places⟩ := added_items seat at_ (fun y ly my => (late.named.apart _ my ly).elim) (fun i y h => (w.seated.members y).mpr ⟨i,h⟩) (live := []) added _ timed_ fun y my => by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp my
    exact (made (seed p mp).2).1
  have itemOf : ∀ e, e ∈ (z.map fun p => (p.1.1,p.2.2)).map (Timed.item a start reg us place) ↔
      ∃ p ∈ z, e = ⟨p.1.1.wait a,(wide a start reg us place).seed p.1.1.user p.1.1.demand⟩ := by
    intro e
    rw [List.map_map,List.mem_map]
    exact ⟨fun ⟨p,mp,h⟩ => ⟨p,mp,h ▸ (time p mp).2.1⟩,fun ⟨p,mp,h⟩ => ⟨p,mp,h ▸ (time p mp).2.1⟩⟩
  have lazy_ {q : Slot} (st : Stands a start place q) : Lazy us (chosen a q.user q.demand) := by
    obtain ⟨_,_,mem⟩ := st.provider
    exact (w.seated.members _).mpr ⟨_,mem⟩
  -- No provider is a named file.
  have idle_ : idle = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun e me => ?_
    obtain ⟨p,mp,rfl⟩ := (itemOf e).mp (perm.symm.subset (List.mem_append_left _ me))
    exact absurd (loaded _ me) (by simp)
  subst idle_
  rw [List.nil_append] at perm
  refine ⟨l,?_,?_,fun e me => ?_⟩
  · have only_ : tab told reg reg = told := by simp [tab]
    refine ⟨by rw [only_]; exact at_,fun k e u j cl _ _ _ h => ?_,fun _ _ _ y _ _ _ my out _ => (out my).elim,?_,fun k e _ h => ?_,by simpa using held,fun p mp => ?_,?_,last_,hg,hw,fun _ h => .inl h,fun _ h => h,
      fun _ _ _ _ _ _ _ h => by (rw [show chosen0.walked.keys = [] from clean] at h; cases h),fun _ _ _ _ _ _ _ _ _ my out _ _ _ => (out my).elim,?_,fun p mp => ?_⟩
    · rw [none_] at h; cases h
    · change ScanNames.Fine scan1.defined; rw [defined_]; exact fresh.1
    · have h : ScanNames.Has scan1.defined (label e) := h
      rw [defined_] at h; exact (fresh.2 _ h).elim
    · obtain ⟨n,h1,h2,h3⟩ := places p mp
      rw [List.getElem?_map] at h1
      obtain ⟨y,hy,ey⟩ := Option.map_eq_some_iff.mp h1
      have e1 : y.1.1 = p.2 := congrArg Prod.fst ey
      have at1 : (qs.zipIdx 0)[n]? = some y.1 := by rw [ez,List.getElem?_map,hy]; rfl
      rw [List.getElem?_zipIdx] at at1
      obtain ⟨q0,hq,eq⟩ := Option.map_eq_some_iff.mp at1
      have e2 : q0 = p.2 := by rw [← e1,← eq]
      subst e2
      have s := each _ _ hq
      obtain ⟨st,late,_⟩ := made s
      refine { st with here := ?_, gives := offers s, number_ := h3, after_ := fun _ _ => late }
      change queue.val[p.1.position]? = _
      rw [h2,first_,Nat.zero_add,slots,List.getElem?_map,hq]; rfl
    · have := added.short
      rw [List.length_map] at this
      exact Nat.le_trans this (Nat.le_of_eq len)
    · obtain ⟨vs,hv,_⟩ := visits
      unfold Chosen.visits at hv
      show ∃ vs, chosen0.order = .Scan vs
      cases e : chosen0.order with
      | Scan vs => exact ⟨vs,rfl⟩
      | Speculative | LldDepthFirst | LldWatched => rw [e] at hv; cases ok_inj hv
    · obtain ⟨p',mp',e⟩ := (itemOf _).mp (perm.symm.subset (List.mem_map_of_mem (f := item a start reg us place pl) mp))
      obtain ⟨_,s⟩ := seed p' mp'
      rw [e]
      have ed : p.2.demand = p'.1.1.demand := congrArg (fun x : Item => x.wait.demand) e
      rw [ed]
      exact s.open_
  · intro p mp d ask hard late_ unread ⟨y,zy,offer⟩ near
    have known : a.entry d.ref.key ≠ none := fun e => by
      obtain ⟨j,hj⟩ := (w.seated.members y).mp zy
      obtain ⟨x,row,hit⟩ := offer.answers
      exact w.base.missing _ e j ⟨y,hj,x,row,hit.1⟩
    obtain ⟨q,mq,rfl,rfl⟩ := cover p mp d ask hard late_ unread known near
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp mq
    have : (q,n) ∈ qs.zipIdx 0 := List.mem_zipIdx_iff_getElem?.mpr hn
    rw [ez] at this
    obtain ⟨p,mp,ep⟩ := List.mem_map.mp this
    refine perm.subset ((itemOf _).mpr ⟨p,mp,?_⟩)
    rw [ep]; rfl
  · obtain ⟨p,mp,rfl⟩ := (itemOf e).mp (perm.symm.subset me)
    obtain ⟨_,s⟩ := seed p mp
    obtain ⟨st,_,up⟩ := made s
    obtain ⟨x,row,key⟩ := offers s
    exact ⟨_,s.user,_,s.ask,s.hard,s.open_.1,⟨_,lazy_ st,.inl (by decide),x,row,⟨key,.inl st.plain⟩,.inl st.plain⟩,.inr up,rfl⟩

/-- **Bald's scan loads the members that the reference linker loads, in the same order.** The queue holds the open references of the
named files (`Seed`), and the loop ends when nothing waits. -/
theorem scan_loads (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl)
    (late : Late members m a start reg told us place pl G used) (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → Line a start us reg ys place)
    {V : Table → State (σ := σ) → Prop} (calm : Calm members names lists m rename definitions raise a start reg us place used V) {t t' : Table} {flags : Slice Bool}
    (at_ : At a t told flags) {chosen0 : Chosen (σ := σ)} {scan0 scan1 : Scan (σ := σ)} {queue : alloc.vec.Vec Entry} {causes : AppendRows.Causes} {qs : List Slot} {head zero : Std.Usize}
    (none_ : ∀ n, ClaimStep.got chosen0 n = none) (clean : chosen0.walked.keys = []) (hg : chosen0.group_shadows = G) (hw : ScanScript.Plain chosen0.map_walk)
    (visits : ∃ vs, chosen0.visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, a.file i.val = some p → vs.val[i.val]? = some v → To a.base.order v i.val ∧ v.pass.val = 0)
    (slots : queue.val = qs.map Slot.entry) (each : ∀ n q, qs[n]? = some q → Seed a start reg us place causes.val n q)
    (cover : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early (wide a start reg us place) d → ¬Met (wide a start reg us place) ((wide a start reg us place).seed p d) reg d → a.entry d.ref.key ≠ none →
      (p ∈ start ∨ (place p).unit ≤ (place (chosen a p d)).unit) → ∃ q ∈ qs, q.user = p ∧ q.demand = d)
    (empty : Held a.base.order scan0.pending []) (fresh : ScanNames.Fine scan0.defined ∧ ∀ n, ¬ScanNames.Has scan0.defined n)
    (first_ : zero.val = 0) (last_ : head.val = queue.val.length)
    (visit : bald_resolve_extract_drain.wait_for_first_visits t chosen0 queue.deref causes.deref flags scan0 zero = ok scan1)
    (before : V t ⟨head,chosen0,queue,causes,flags,scan1⟩) {s' : State (σ := σ)}
    (run : Rounds members names lists m rename definitions raise t ⟨head,chosen0,queue,causes,flags,scan1⟩ t' s') {u} (end_ : s'.scan.pending.pop = ok (none,u))
    {linked : List Object} (reference : Links start us linked) :
    ∃ ys, At a t' (tab told reg (reg ++ ys)) s'.flags ∧ (∀ o, o ∈ linked ↔ o ∈ reg ++ ys) ∧ open Classical in linked.filter (· ∉ reg) = ys := by
  obtain ⟨l,now,seeds⟩ := starts (command [] (by simp)) w seat late at_ none_ clean hg hw visits slots each cover empty fresh (calm.size before) first_ last_ visit
  obtain ⟨ys,done_,lazy_,replay⟩ := rounds_exact w seat late calm run end_ now before
  have right := (command ys lazy_).ordered w.seated w.base lazy_
  exact ⟨ys,done_,replay.exact right seeds reference⟩
/-- **What `settle_in_scan_order` does.** It starts with an empty queue of turns, calls `wait_for_first_visits`, and makes rounds until
nothing waits. In the translation the table is the same value throughout, as in `ScanRounds`. -/
theorem scan_run {E : Type} (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)
    {d d' : bald_resolve_extract_drain.DrainState (σ := σ)} {zero head' : Std.Usize} {e e' : E} (order : ScanVisits.ScanOrder)
    (plain : ∀ {scan0 scan1 s0 v k i s1 q}, Held order scan0.pending [] →
      bald_resolve_extract_drain.wait_for_first_visits d.lazy d.chosen d.queue.deref d.causes.deref d.live scan0 zero = ok scan1 →
      Rounds members names d.definitions m rename d.read_definitions raise d.lazy ⟨d.queue.len,d.chosen,d.queue,d.causes,d.live,scan1⟩ d.lazy s0 →
      Turn members m d.read_definitions d.lazy s0 v k i true s1 → s1.queue.val[i.val]? = some q → q.upgrade_common = false)
    (fits : ∀ i defs refs, ServeScan.listOf d.definitions i = ok (some (defs,refs)) → ScanAppend.Fits d.lazy refs) (still : ∀ row, raise d.lazy row d.lazy)
    (run : bald_resolve_extract_drain.settle_in_scan_order members names extract d m rename zero e = ok (.Ok (),d',head',e')) :
    ∃ (scan0 scan1 : Scan (σ := σ)) (s' : State (σ := σ)), Held order scan0.pending [] ∧ (ScanNames.Fine scan0.defined ∧ ∀ n, ¬ScanNames.Has scan0.defined n) ∧
      bald_resolve_extract_drain.wait_for_first_visits d.lazy d.chosen d.queue.deref d.causes.deref d.live scan0 zero = ok scan1 ∧
      Rounds members names d.definitions m rename d.read_definitions raise d.lazy ⟨d.queue.len,d.chosen,d.queue,d.causes,d.live,scan1⟩ d.lazy s' ∧
      d'.live = s'.flags ∧ ∃ u, s'.scan.pending.pop = ok (none,u) := by
  unfold bald_resolve_extract_drain.settle_in_scan_order at run
  obtain ⟨w,h1,run⟩ := bound run
  obtain ⟨w',h1',good,none_,_⟩ := ScanQueue.default_exact
  cases ok_inj (h1'.symm.trans h1)
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨ds,h2,run⟩ := bound run
  obtain ⟨scan1,first_,run⟩ := bound run
  obtain ⟨⟨r,q,ca,fl,c,h,e1⟩,loop_,run⟩ := bound run
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (ok_inj run)
  obtain ⟨rfl,_⟩ := Prod.mk.inj rest
  obtain ⟨s',rounds,flags,u,end_⟩ := ScanRounds.loop_rounds members names extract d.definitions m rename d.read_definitions raise (s := ⟨d.queue.len,d.chosen,d.queue,d.causes,d.live,scan1⟩)
    (plain ⟨good,by rw [none_]; exact .refl _,by simp⟩ first_) fits still loop_ rfl
  exact ⟨_,scan1,s',⟨good,by rw [none_]; exact .refl _,by simp⟩,ScanNames.new_exact h2,first_,rounds,flags.symm,u,end_⟩
#print axioms scan_run
#print axioms starts
#print axioms scan_loads
end ScanStart

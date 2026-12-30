import GroupRound

/-! **`scan_loads` needs no assumption about `GroupPasses`** beyond what its two functions note (`Tracks`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Provides Shelf Place Lazy Due Item)
namespace GroupCalm
open GroupTrack GroupScan
open DrainRun AppendRows DrainStep ScanReplay
open ScanTurn (Spot Held)
open ScanVisits (ScanOrder Visit Placed To rankOf startOf due)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ProviderPick (number label)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg : List Object}
variable {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {lists : Lists (σ := σ)} {m : M} {rename : R}
  {definitions : Slice bald_resolve_extract_queue.ReadDefinition} {raise : Table → Member → Table → Prop}

theorem laid (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → Command a start us reg ys place) :
    Laid a us place pl start reg where
  whole := whole w seat command
  placed := seat.placed
  file := seat.file
  within := w.base.within
  sub := w.base.sub
  member := w.seated.members
  found o mo out := by
    obtain ⟨i,hi⟩ := (command [] (by simp)).files o (List.mem_append_left _ mo) out
    exact ⟨_,hi⟩
  begin_ o mo := ((command [] (by simp)).named o).mpr (.inl mo)
  differ p mp out y ly := ScanStart.shelves_differ (command [] (by simp)) mp out ly

omit [Calls σ] in
/-- Each reference that waits is for a visit to the member that is chosen for it. -/
theorem spot_member {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg place t s live l) {y : Spot × Slot} (my : y ∈ l) :
    a.member y.1.member = some (chosen a y.2.user y.2.demand) := by
  have mine := now.each y my
  obtain ⟨n,h1,h2⟩ := mine.number_
  obtain ⟨n',h3,h4⟩ := mine.provider
  cases Option.some.inj (h1.symm.trans h3)
  rw [← h2]; exact h4

omit [Calls σ] in
theorem spots_of {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg place t s live l) : Spots a l := fun y my =>
  ⟨(now.held.fits y.1 (List.mem_map_of_mem my)).2.2.2,_,spot_member now my⟩

omit [Calls σ] in
/-- The reference that `pop` gives is the first. -/
theorem popped (seat : Placing a start reg us place pl) {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg place t s live l) {w0 v k i}
    (pop : s.scan.pending.pop = ok (some (v,k,i),w0)) : ∃ x q, (x,q) ∈ l ∧ x.visit = v ∧ x.sweep = k ∧ i.val = x.position ∧
      ∀ y ∈ l, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due := by
  obtain ⟨stop,go⟩ := ScanTurn.turn_exact seat.placed now.held
  have ne : l.map Prod.fst ≠ [] := fun e => by
    obtain ⟨u,h⟩ := stop e
    cases ok_inj (h.symm.trans pop)
  obtain ⟨x,rest,i',u',h,at_,split_,held,least,_⟩ := go ne
  cases ok_inj (h.symm.trans pop)
  obtain ⟨q,l',perm,rest_⟩ := pick_pair split_
  refine ⟨x,q,perm.mem_iff.mpr List.mem_cons_self,rfl,rfl,at_,fun y my => ?_⟩
  rcases List.mem_cons.mp (perm.mem_iff.mp my) with rfl | my
  · exact Due.lt_irrefl _
  · exact least y.1 (rest_.mem_iff.mpr (List.mem_map_of_mem my))

/-- What the turn of the first reference does. -/
theorem Noted.turned (e : Laid a us place pl start reg) {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg K)
    {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} {notes : Notes} {u : Option Visit} {time : Due} (now : Now a us start reg place t s live l)
    (n : Noted K a us place pl start reg s.chosen.group_passes live l notes u time) {x : Spot} {q : Slot} (mx : (x,q) ∈ l)
    (first : ∀ y ∈ l, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due) {k c1 passed1 b g}
    (h0 : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.sweep_key x.visit x.sweep = ok k) (h1 : bald_resolve_extract_drain.pass_over t s.chosen s.scan.passed k = ok (c1,passed1))
    (h2 : bald_resolve_group_passes.tracking.GroupTracking.allows c1.group_passes x.visit = ok (b,g)) :
    ∃ s' now', Noted K a us place pl start reg g live l s' (some x.visit) now' ∧
      (b = true ↔ s'.Made (wide a start reg us place).size (item a start reg us place pl (x,q)).due) :=
  n.turn tracks e (spots_of now) mx (fun y my => spot_order (x := (x,q)) e (spots_of now _ mx) (spots_of now _ my) (first y my)) h0 h1 h2

/-- **`GroupPasses` skips no visit that an open name needs.** -/
theorem Noted.idle (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (e : Laid a us place pl start reg)
    {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg K)
    {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} {notes : Notes} {u : Option Visit} {time : Due} (now : Now a us start reg place t s live l)
    (n : Noted K a us place pl start reg s.chosen.group_passes live l notes u time) {w0 v k i} (pop : s.scan.pending.pop = ok (some (v,k,i),w0)) :
    Idle a t s live v k i ∧ ∀ (q0 : Entry) n0, s.queue.val[i.val]? = some q0 → a.entry n0 = some q0.entry → ¬GroupScan.Gone reg n0 := by
  obtain ⟨x,q,mx,rfl,rfl,at_,first⟩ := popped seat now pop
  have mine := now.each (x,q) mx
  have asked : ¬GroupScan.Gone reg q.demand.ref.key := fun h => mine.asked ((served mine.plain).mpr h)
  have same (q0 : Entry) n (h : s.queue.val[i.val]? = some q0) (he : a.entry n = some q0.entry) : n = q.demand.ref.key := by
    rw [at_] at h
    cases Option.some.inj (h.symm.trans mine.here)
    exact w.distinct _ _ _ _ he mine.entry rfl
  refine ⟨?_,fun q0 n0 h he => by rw [same q0 n0 h he]; exact asked⟩
  rintro ⟨k,c1,passed1,g,h0,h1,h2⟩ q0 n0 h he
  rw [same q0 n0 h he]
  obtain ⟨s2,now2,n2,made⟩ := n.turned e tracks now mx first h0 h1 h2
  by_contra open_
  have ho := spot_member now mx
  have fo := e.sub _ _ ho
  have good := n2.good.made (List.mem_map_of_mem (f := item a start reg us place pl) mx) (fun f mf => by
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf; exact first y my) (fun mu => by
      by_cases out : q.user ∈ start
      · exact .inl out
      obtain ⟨j,hj⟩ := e.found q.user mu out
      refine .inr ⟨_,j,rfl,hj,fun lt => ?_⟩
      obtain ⟨_,due_,lazy_,_,up⟩ := n2.good.named _ (List.mem_map_of_mem mx) mu out
      have before := read_order e.placed e.file e.within hj (e.within _ _ fo) (spots_of now _ mx).1 x.sweep.val (by
        rw [e.file _ _ fo]; exact e.differ q.user mu out _ ((e.member _).mpr ⟨_,ho⟩))
      rw [ite_eq_left lt] at before
      have after : (place q.user).time.Lt (item a start reg us place pl (x,q)).due := by
        rw [due_]
        unfold LinkResolve.Table.seed
        rw [ite_eq_right (by exact out)]
        exact next_later (e.whole.small _ (.inr lazy_)) up
      exact Due.lt_irrefl _ (Due.lt_trans before after)) open_
  cases made.mpr good

/-- What `GroupPasses` is asked in a turn. -/
theorem turn_notes {t : Table} {s s1 : State (σ := σ)} {v : Visit} {k : Std.U32} {i : Std.Usize} {b : Bool} {q : Entry} (turn : Turn members m definitions t s v k i b s1)
    (here : s.queue.val[i.val]? = some q) (kind : q.upgrade_common = false) (plain : ScanScript.Plain s.chosen.map_walk) :
    ∃ k' c1 passed1 allowed, bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.sweep_key v k = ok k' ∧ bald_resolve_extract_drain.pass_over t s.chosen s.scan.passed k' = ok (c1,passed1) ∧
      bald_resolve_group_passes.tracking.GroupTracking.allows c1.group_passes v = ok (allowed,s1.chosen.group_passes) ∧ (b = true → allowed = true) := by
  obtain ⟨w1,qs,qs',_,e1,_,run⟩ := turn.run
  exact ScanDrop.turn_passes members (scan := { s.scan with pending := w1 }) (q := q) (by rw [e1]; exact here) kind plain run

/-- The notes are right after a round, too. -/
theorem Noted.round (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (e : Laid a us place pl start reg)
    {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg K)
    {V : Table → State (σ := σ) → Prop} (quiet : Quiet members names lists m rename definitions raise a us place V)
    {t t' : Table} {s s' : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} {notes : Notes} {u : Option Visit} {time : Due} (before : V t s) (now : Now a us start reg place t s live l)
    (n : Noted K a us place pl start reg s.chosen.group_passes live l notes u time) (round : Round members names lists m rename definitions raise t s t' s') :
    ∃ live l notes u time, Now a us start reg place t' s' live l ∧ Noted K a us place pl start reg s'.chosen.group_passes live l notes u time := by
  have after := quiet.step before round
  obtain ⟨w0,v,k,i,pop⟩ := round_pops round
  obtain ⟨live',l',now',_,went,_⟩ := round_local w seat now round pop (n.idle w seat e tracks now pop).1 (quiet.turns before pop) (fun p z d hd => e.whole.early p (.inr z) d hd) (quiet.size after) (quiet.onward after)
  refine ⟨live',l',?_⟩
  obtain ⟨x0,q0,mx0,ev,ek,ei,first0⟩ := popped seat now pop
  have here := (now.each _ mx0).here
  have kind := (now.each _ mx0).kind
  rw [← ei] at here
  rcases went with ⟨rfl,fewer,b,s1,turn,gp⟩ | ⟨x,q,rest,perm,first,ev',ek',rfl,more,s1,j,turn,ej,row,hr,ext⟩
  · obtain ⟨k',c1,passed1,allowed,h0,h1,h2,_⟩ := turn_notes turn here kind now.walk
    subst ev ek
    obtain ⟨s2,now2,n2,_⟩ := n.turned e tracks now mx0 first0 h0 h1 h2
    rw [gp]
    exact ⟨s2,_,now2,now',n2.drops fewer⟩
  · obtain ⟨k',c1,passed1,allowed,h0,h1,h2,yes⟩ := turn_notes turn here kind now.walk
    subst ev' ek'
    have mx : (x,q) ∈ l := perm.mem_iff.mpr List.mem_cons_self
    have all : ∀ y ∈ l, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due := fun y my => by
      rcases List.mem_cons.mp (perm.mem_iff.mp my) with rfl | my
      · exact Due.lt_irrefl _
      · exact first y my
    obtain ⟨s2,now2,n2,made⟩ := n.turned e tracks now mx all h0 h1 h2
    obtain ⟨s3,n3⟩ := n2.grown tracks e (now.each _ mx).gives (spots_of now) (spots_of now') perm first (made.mp (yes rfl)) (spot_member now mx) more ej now'.at_ hr ext
    exact ⟨s3,_,_,now',n3⟩

/-- **The notes of `GroupPasses` are right at the start of each round.** So the states that the loop visits meet `Calm`. -/
theorem calm_of (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → Command a start us reg ys place)
    {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg K)
    {V : Table → State (σ := σ) → Prop} (quiet : Quiet members names lists m rename definitions raise a us place V) :
    Calm members names lists m rename definitions raise a us place fun t s => V t s ∧ ∃ live l notes u time, Now a us start reg place t s live l ∧
      Noted K a us place pl start reg s.chosen.group_passes live l notes u time := by
  have e := laid w seat command
  refine { step := ?_, onward := fun v => quiet.onward v.1, size := fun v => quiet.size v.1, turns := fun v => quiet.turns v.1, read := quiet.read, open_ := ?_ }
  · rintro t s t' s' ⟨before,live,l,notes,u,time,now,n⟩ round
    exact ⟨quiet.step before round,n.round w seat e tracks quiet before now round⟩
  · rintro t s live' w0 v k i ⟨_,live,l,notes,u,time,now,n⟩ at_ pop
    obtain ⟨idle_,open_⟩ := n.idle w seat e tracks now pop
    intro skips q0 n0 h he
    obtain ⟨y,my,py⟩ := idle_ skips q0 n0 h he
    have ly := (now.from_ y my).resolve_left fun r => open_ q0 n0 h he ⟨y,r,py⟩
    obtain ⟨j,hj⟩ := (e.member y).mp ly
    exact ⟨y,(at_.flag _ _ hj).mp ((now.at_.flag _ _ hj).mpr my),py⟩

/-- The notes before the scan: the names in `rs` have a strong reference from the command line. -/
def rooted (rs : List Nat) : Notes := ⟨fun k => if k ∈ rs then { seen := true } else {}, fun _ _ => False⟩

/-- A name from the command line has a definition in a named file, or no member has it. So it loads nothing. -/
def Settled (us : List (List Shelf)) (reg : List Object) (k : Nat) : Prop := Gone reg k ∨ ∀ y, Lazy us y → ¬Provides k y

omit [Calls σ] in
/-- Before the first turn only the names of the command line are noted, and every open reference of a named file waits. -/
theorem Noted.begins (e : Laid a us place pl start reg)
    {K : Passes (σ := σ) → Notes → Option Visit → Prop} {g : Passes (σ := σ)} {l : List (Spot × Slot)}
    (seeds : LinkResolve.Seeds (wide a start reg us place) (l.map (item a start reg us place pl)))
    {rs : List Nat} (settled : ∀ k ∈ rs, Settled us reg k) (none_ : K g (rooted rs) none) :
    Noted K a us place pl start reg g reg l (rooted rs) none ⟨0,0,0,0⟩ := by
  have low (d : Due) : ¬d.Lt ⟨0,0,0,0⟩ := by unfold LinkResolve.Due.Lt; dsimp only; omega
  have hard_ {p : Object} {d : Demand} (hd : d ∈ hard p) : d ∈ LinkResolve.demands .gnu [p] ∧ d.ref.weak = false := by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hd; exact ⟨h1,by simpa using h2⟩
  refine ⟨none_,⟨⟨fun k h => (by simp only [rooted] at h; split at h <;> cases h),fun k h open_ some_ => ?_,fun y ⟨f,mf,_,_,r⟩ yes => ?_⟩,fun _ h => h,fun _ h => .inl h,fun p mp r => ⟨low _,fun d hd open_ some_ up => ?_⟩,fun _ _ => low _,fun f mf mu no => ?_⟩,fun _ h => (by cases h)⟩
  · by_cases mk : k ∈ rs
    · obtain ⟨_,⟨y,ly,py,_⟩,_⟩ := some_
      exact ((settled k mk).elim open_ fun no => no y ly py).elim
    · simp only [Flag.Asked,rooted,ite_eq_right mk] at h
      cases h.1
  · obtain ⟨p,mp,d,h1,h2,late,⟨z,lz,off⟩,_,rfl⟩ := seeds.only _ mf
    have hd : d ∈ hard p := List.mem_filter.mpr ⟨h1,by simpa using h2⟩
    have open_ : ¬Served reg d := fun h => late (e.whole.early p (.inl mp) d hd h)
    have flat := e.whole.plain p (.inl mp) d hd
    rcases r.mp yes mp with h | ⟨_,_,h,_⟩
    · exact (e.whole.quiet p h d hd (fun h => open_ ((served flat).mpr h)) _ ⟨z,lz,(offers flat).mp off,rfl⟩).elim
    · cases h
  · obtain ⟨h1,h2⟩ := hard_ hd
    have flat := e.whole.plain p (.inl mp) d hd
    obtain ⟨_,y,ly,py,_⟩ := some_
    exact seeds.all p mp d h1 h2 (fun ⟨g,m,h,_⟩ => open_ ((served flat).mp ⟨g,m,h⟩)) (fun ⟨g,m,_,h⟩ => open_ ((served flat).mp ⟨g,m,h⟩)) ⟨y,ly,(offers flat).mpr py⟩ (.inr up)
  · obtain ⟨p,mp,d,h1,h2,late,⟨y,ly,off⟩,up,rfl⟩ := seeds.only _ mf
    have hd : d ∈ hard p := List.mem_filter.mpr ⟨h1,by simpa using h2⟩
    have open_ : ¬Served reg d := fun h => late (e.whole.early p (.inl mp) d hd h)
    have flat := e.whole.plain p (.inl mp) d hd
    obtain ⟨b1,b2,_⟩ := sooner e.whole (.inl ⟨mp,no⟩) hd (fun h => open_ ((served flat).mpr h)) ly ((offers flat).mp off)
    exact ⟨hd,rfl,b1,b2,up.resolve_left no⟩

/-- **Bald's scan loads the members that the reference linker loads, in the same order**, as `scan_loads` says, for every `GroupPasses` that notes
what `Tracks` says, and before the scan only names of the command line that load nothing. -/
theorem group_loads (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → Command a start us reg ys place)
    {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg K)
    {V : Table → State (σ := σ) → Prop} (quiet : Quiet members names lists m rename definitions raise a us place V) {t t' : Table} {flags : Slice Bool}
    (at_ : At a t reg flags) {chosen0 : Chosen (σ := σ)} {scan0 scan1 : bald_resolve_extract_drain.Scan (σ := σ)} {queue : alloc.vec.Vec Entry} {causes : AppendRows.Causes} {qs : List Slot} {head zero : Std.Usize}
    (none_ : ∀ n, ClaimStep.got chosen0 n = none) (clean : chosen0.walked.keys = []) (hg : chosen0.group_shadows.entries = []) (hw : ScanScript.Plain chosen0.map_walk)
    {rs : List Nat} (settled : ∀ k ∈ rs, Settled us reg k) (notes : K chosen0.group_passes (rooted rs) none)
    (visits : ∃ vs, chosen0.visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, a.file i.val = some p → vs.val[i.val]? = some v → To a.base.order v i.val ∧ v.pass.val = 0)
    (slots : queue.val = qs.map Slot.entry) (each : ∀ n q, qs[n]? = some q → ScanStart.Seed a start reg causes.val n q)
    (cover : ∀ p ∈ reg, ∀ d ∈ LinkResolve.demands .gnu [p], d.ref.weak = false → ¬Served reg d → a.entry d.ref.key ≠ none →
      (p ∈ start ∨ (place p).unit ≤ (place (chosen a p d)).unit) → ∃ q ∈ qs, q.user = p ∧ q.demand = d)
    (empty : Held a.base.order scan0.pending []) (fresh : ScanNames.Fine scan0.defined ∧ ∀ n, ¬ScanNames.Has scan0.defined n)
    (first_ : zero.val = 0) (last_ : head.val = queue.val.length)
    (visit : bald_resolve_extract_drain.wait_for_first_visits t chosen0 queue.deref causes.deref flags scan0 zero = ok scan1)
    (before : V t ⟨head,chosen0,queue,causes,flags,scan1⟩) {s' : State (σ := σ)}
    (run : Rounds members names lists m rename definitions raise t ⟨head,chosen0,queue,causes,flags,scan1⟩ t' s') {u} (end_ : s'.scan.pending.pop = ok (none,u))
    {linked : List Object} (reference : LinkResolve.Links start us linked) :
    ∃ ys, At a t' (reg ++ ys) s'.flags ∧ (∀ o, o ∈ linked ↔ o ∈ reg ++ ys) ∧ open Classical in linked.filter (· ∉ reg) = ys := by
  have e := laid w seat command
  obtain ⟨l,now,seeds⟩ := ScanStart.starts (command [] (by simp)) w seat at_ none_ clean hg hw visits slots each cover empty fresh (quiet.size before) first_ last_ visit
  have n := Noted.begins e seeds settled notes
  obtain ⟨ys,done_,lazy_,replay⟩ := rounds_exact w seat (fun p z d hd served => (command [p] (by simpa using z)).early p (by simp) d (List.mem_filter.mp hd).1 (by simpa using (List.mem_filter.mp hd).2) served)
    (calm_of w seat command tracks quiet) run end_ now ⟨before,_,_,_,_,_,now,n⟩
  have right := (command ys lazy_).ordered w.seated w.base lazy_
  exact ⟨ys,done_,replay.exact right seeds reference⟩
#print axioms calm_of
#print axioms group_loads
end GroupCalm

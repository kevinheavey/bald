import ScanLate
import ScanKeeps
import LinkResolveIdle
import ScanDrop
import ServeScan
import DrainStep

/-! Each round of `settle_in_scan_order` is a step of the replay in GNU ld's scan order (`Replay`). The state of the loop stands
beside the references that wait, each with the file and the demand that it is for. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Provides Shelf Place Lazy Due Item Replay Early Met demands)
namespace ScanReplay
open DrainRun AppendRows DrainStep
open ScanTurn (Spot Held)
open ScanVisits (ScanOrder Visit Placed To)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ServeScan (Names Listed listOf)
open ProviderPick (number several label)
open ScanRecord (Kind)
open ScanAsks (Named tab tab_mem tab_add tab_served)
open ScanLate (Shades Lies Hid)
open GroupShadow (Shaded definer)
open ScanTwins (Fresh)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Scan := bald_resolve_extract_drain.Scan (σ := σ)
abbrev Walk := bald_resolve_map_walk.MapWalk (σ := σ)
abbrev Lists := Option (bald_resolve_extract_walks.lists.MemberLists (σ := σ))

/-- What the loop changes. -/
structure State where
  head : Std.Usize
  chosen : Chosen (σ := σ)
  queue : alloc.vec.Vec Entry
  causes : Causes
  flags : Slice Bool
  scan : Scan (σ := σ)

/-- The names that a member writes down, from its symbols or from its prepared list. -/
def Written (t : Table) (s : Member) : Option Listed → List (Name × Kind) → Prop
  | none, es => ∃ ls, List.Forall₂ (fun p l => ScanRecord.rowNames t p = ok l) (s.1.val.zip s.2.2.val) ls ∧ es = ls.flatten
  | some (defs,_), es => ∃ ls, List.Forall₂ (fun p l => ScanListed.entryNames t p = ok l) defs.val ls ∧ es = ls.flatten

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (lists : Lists (σ := σ)) (m : M) (rename : R) (definitions : Slice bald_resolve_extract_queue.ReadDefinition) (raise : Table → Member → Table → Prop)

/-- A reference is taken from the queue, and `has_turn` answers `b`. -/
structure Turn (t : Table) (s : State (σ := σ)) (v : Visit) (k : Std.U32) (i : Std.Usize) (b : Bool) (s' : State (σ := σ)) : Prop where
  run : ∃ w q q', s.scan.pending.pop = ok (some (v,k,i),w) ∧ (q : Slice Entry).val = s.queue.val ∧ s'.queue.val = (q' : Slice Entry).val ∧
    bald_resolve_extract_drain.has_turn members t s.chosen m (q,s.causes.deref,s.flags) definitions { s.scan with pending := w } (v,k,i) =
      ok (b,s'.chosen,q',s'.scan)
  same : s'.head = s.head ∧ s'.causes = s.causes ∧ s'.flags = s.flags

/-- One round of the loop. `raise` says which table the scan sees after the names of a member are raised, as for `SettleRun.Step`. -/
inductive Round : Table → State (σ := σ) → Table → State (σ := σ) → Prop
  | over {t s s' v k i} : Turn members m definitions t s v k i false s' → Round t s t s'
  | idle {t s s' v k i} {q : Entry} : Turn members m definitions t s v k i true s' → s'.queue.val[i.val]? = some q → q.wanted t s'.flags = ok none → Round t s t s'
  | refuse {t s s' v k i admitted} {q : Entry} {j : Std.Usize} : Turn members m definitions t s v k i true s' → s'.queue.val[i.val]? = some q →
      q.wanted t s'.flags = ok (some j) → Chosen.admits s'.chosen t q j = ok (false,admitted) → Round t s t { s' with chosen := admitted }
  | load {t s s1 v k i admitted later after noted causes' queue' flags' seen'} {q : Entry} {j : Std.Usize} {scan2 : Scan (σ := σ)} {q2 q3 : Slice Entry} {s'} :
      Turn members m definitions t s v k i true s1 → s1.queue.val[i.val]? = some q →
      q.wanted t s1.flags = ok (some j) → Chosen.admits s1.chosen t q j = ok (true,admitted) →
      ServeScan.Takes members names lists t later m rename true q j s1.queue s1.causes i s1.flags admitted s1.scan.defined (.Ok (some j)) after causes' queue' flags' seen' →
      (∀ row, members.call m j = ok (some row) → raise t row later) →
      bald_resolve_extract_drain.note_extracted members names later after m rename { s1.scan with defined := seen' } v j = ok (noted,scan2) →
      q2.val = queue'.val →
      bald_resolve_extract_drain.wait_for_next_visits members later m (q2,flags') scan2 (v,k,i) (j,s1.head) = ok (q3,s'.scan) →
      s'.queue.val = q3.val → s'.head.val = s'.queue.val.length → s'.chosen = noted → s'.causes = causes' → s'.flags = flags' → Round t s later s'

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg told : List Object} {G : Shaded} {used : Object → Prop}

/-- `pl` gives the places of the inputs by number, and the scan order has them. -/
structure Placing (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) : Prop where
  placed : Placed a.base.order (wide a start reg us place).size pl
  file : ∀ i o, a.file i = some o → pl i = place o
  small : a.base.order.rank.val.length < 2^32
  /-- The members of an archive have numbers in a row. -/
  rowed : ∀ i j n, i ≤ n → n ≤ j → j < a.base.order.rank.val.length → starts a i = starts a j → starts a n = starts a i
  apart : ∀ o, Lazy us o → o ∉ reg

/-- A reference that waits in the queue, for this file and demand. -/
structure Waits (a : Archives) (start reg : List Object) (place : Object → Place) (queue : List Entry) (x : Spot) (q : Slot) : Prop extends Stands a start place q where
  here : queue[x.position]? = some q.entry
  gives : Provides q.demand.ref.key (chosen a q.user q.demand)
  number_ : ∃ k, q.entry.member = some k ∧ number k = x.member
  after_ : q.user ∈ reg → q.user ∉ start → (place (chosen a q.user q.demand)).Lt (place q.user) → q.entry.after_provider = true

/-- The same reference in the replay. -/
noncomputable def item (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (p : Spot × Slot) : Item :=
  ⟨p.2.wait a,p.1.time (wide a start reg us place).size pl⟩

/-- What holds between two rounds. `told` are the named files as the table has them, and `G` notes those in groups that come behind an archive with the same
name. There is no linker script. -/
structure Now (a : Archives) (us : List (List Shelf)) (start reg told : List Object) (place : Object → Place) (pl : Nat → Place) (G : Shaded) (t : Table) (s : State (σ := σ))
    (live : List Object) (waits : List (Spot × Slot)) : Prop where
  at_ : At a t (tab told reg live) s.flags
  known : Known a live s.chosen
  /-- Every name that a loaded member defines has a provider. -/
  full : ∀ k e (u : Std.Usize) y, a.entry k = some e → several e = true → u.val = label e → y ∈ live → y ∉ reg → Provides k y → ClaimStep.got s.chosen u ≠ none
  fine : ScanNames.Fine s.scan.defined
  names : ∀ k e, a.entry k = some e → ScanNames.Has s.scan.defined (label e) → ∃ y ∈ live, y ∉ reg ∧ Provides k y
  held : Held a.base.order s.scan.pending (waits.map Prod.fst)
  each : ∀ p ∈ waits, Waits a start reg place s.queue.val p.1 p.2
  few : waits.length ≤ s.queue.val.length
  head : s.head.val = s.queue.val.length
  shadow : s.chosen.group_shadows = G
  walk : ScanScript.Plain s.chosen.map_walk
  from_ : ∀ o ∈ live, o ∈ reg ∨ Lazy us o
  kept : ∀ o ∈ reg, o ∈ live
  /-- For a name that members of one archive share, the scan notes the archives with a loaded member that has it. -/
  walks : ∀ k e (u i : Std.Usize), a.entry k = some e → e.dup = ok true → u.val = label e → (u,i) ∈ s.chosen.walked.keys → ∃ y ∈ live, y ∉ reg ∧ Provides k y
  walked : ∀ k e (u i : Std.Usize) (n : Nat) y, a.entry k = some e → e.dup = ok true → u.val = label e → y ∈ live → y ∉ reg → a.member n = some y → Provides k y →
    i.val = starts a n → (u,i) ∈ s.chosen.walked.keys
  scan_ : ∃ vs, s.chosen.order = .Scan vs
  /-- No named file defines the name before the turn. -/
  asked : ∀ p ∈ waits, ¬Early (wide a start reg us place) p.2.demand ∧ ¬Met (wide a start reg us place) (item a start reg us place pl p).due reg p.2.demand

theorem held_perm {o : ScanOrder} {w} {l l' : List Spot} (h : Held o w l) (p : l.Perm l') : Held o w l' :=
  ⟨h.good,h.same.trans (p.map _),fun x m => h.fits x (p.mem_iff.mpr m)⟩

theorem pick_pair {l : List (Spot × Slot)} {x : Spot} {rest : List Spot} (h : (l.map Prod.fst).Perm (x :: rest)) :
    ∃ q l', l.Perm ((x,q) :: l') ∧ rest.Perm (l'.map Prod.fst) := by
  obtain ⟨⟨y,q⟩,my,ey⟩ := List.mem_map.mp (h.symm.subset List.mem_cons_self)
  cases ey
  obtain ⟨u,v,rfl⟩ := List.append_of_mem my
  refine ⟨q,u ++ v,List.perm_middle,?_⟩
  have := (List.perm_middle.map Prod.fst).symm.trans h
  exact ((List.perm_cons y).mp this).symm

theorem pick_pairs {gone : List Spot} : ∀ {l : List (Spot × Slot)} {rest : List Spot}, (l.map Prod.fst).Perm (gone ++ rest) →
    ∃ g l', l.Perm (g ++ l') ∧ g.map Prod.fst = gone ∧ rest.Perm (l'.map Prod.fst) := by
  induction gone with
  | nil => exact fun h => ⟨[],_,.refl _,rfl,h.symm⟩
  | cons x gone ih =>
    intro l rest h
    obtain ⟨q,l1,p1,r1⟩ := pick_pair h
    obtain ⟨g,l2,p2,e,r2⟩ := ih r1.symm
    exact ⟨(x,q) :: g,l2,p1.trans (List.Perm.cons _ p2),by simp [e],r2⟩

variable {members names lists m rename definitions raise}
variable {pl : Nat → Place}

omit [Calls σ] in
/-- The flag of a member says whether it is loaded. -/
theorem Now.flag {t : Table} {s : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} (h : Now a us start reg told place pl G t s live l) (seated : Seated a us place)
    (named : Named a start reg us place told) (seat : Placing a start reg us place pl) {i : Nat} {o : Object} (here : a.member i = some o) : s.flags.val[i]? = some true ↔ o ∈ live := by
  have lazy_ : Lazy us o := (seated.members o).mpr ⟨_,here⟩
  rw [h.at_.flag _ _ here,tab_mem]
  exact ⟨fun x => (x.resolve_left fun m => named.apart _ m lazy_).1,fun m => .inr ⟨m,seat.apart _ lazy_⟩⟩

omit [Calls σ] in
theorem Now.perm {t : Table} {s : State (σ := σ)} {live : List Object} {l l' : List (Spot × Slot)} (h : Now a us start reg told place pl G t s live l) (p : l.Perm l') :
    Now a us start reg told place pl G t s live l' :=
  { h with held := held_perm h.held (p.map _), each := fun x mx => h.each x (p.mem_iff.mpr mx), few := by rw [← p.length_eq]; exact h.few, asked := fun x mx => h.asked x (p.mem_iff.mpr mx) }

/-- A reference needs nothing if its member is loaded or the name is defined. -/
theorem drop_first {live : List Object} {x : Spot} {q : Slot} {l l' : List (Spot × Slot)} (split_ : l.Perm ((x,q) :: l'))
    (first : ∀ y ∈ l', ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due) (plain : q.demand.upgrade = false)
    (gone : chosen a q.user q.demand ∈ live ∨ ∃ y ∈ live, y ∉ reg ∧ Provides q.demand.ref.key y) {result : List Object} (rest : Replay (wide a start reg us place) live (l'.map (item a start reg us place pl)) result) :
    Replay (wide a start reg us place) live (l.map (item a start reg us place pl)) result := by
  refine .order (split_.map _) (.drop (fun f mf => ?_) (gone.imp id fun ⟨o,m,out,x,mx,key⟩ => ⟨o,m,fun r => (out r).elim,x,mx,key,.inl plain⟩) rest)
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
  exact first y my

/-- If `GroupPasses` skips the visit in which this reference has its turn, then a loaded member has its name. So the scan needs no such visit. -/
def Idle (a : Archives) (t : Table) (s : State (σ := σ)) (live reg : List Object) (v : Visit) (k : Std.U32) (i : Std.Usize) : Prop :=
  ScanDrop.Skips t s.chosen s.scan.passed v k → ∀ (q : Entry) n, s.queue.val[i.val]? = some q → a.entry n = some q.entry → ∃ y ∈ live, y ∉ reg ∧ Provides n y

/-- Some references are gone. A loaded member has the name of each. -/
def Fewer (live reg : List Object) (l l' : List (Spot × Slot)) : Prop :=
  (∀ p ∈ l', p ∈ l) ∧ ∀ p ∈ l, p ∈ l' ∨ ∃ y ∈ live, y ∉ reg ∧ Provides p.2.demand.ref.key y

theorem Fewer.first {live : List Object} {x : Spot} {q : Slot} {l l' : List (Spot × Slot)} (perm : l.Perm ((x,q) :: l')) (gone : ∃ y ∈ live, y ∉ reg ∧ Provides q.demand.ref.key y) : Fewer live reg l l' :=
  ⟨fun p m => perm.mem_iff.mpr (List.mem_cons_of_mem _ m),fun p m => (List.mem_cons.mp (perm.mem_iff.mp m)).elim (fun e => .inr (by rw [e]; exact gone)) .inl⟩

/-- `has_turn` drops the reference, or leaves it to `serial_step`. -/
theorem turn_step (seat : Placing a start reg us place pl) (seated : Seated a us place) (named : Named a start reg us place told)
    {t : Table} {s s' : State (σ := σ)} {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg told place pl G t s live l)
    {v : Visit} {k : Std.U32} {i : Std.Usize} {b : Bool} (free : Idle a t s live reg v k i) (turn : Turn members m definitions t s v k i b s') :
    ∃ x q l', l.Perm ((x,q) :: l') ∧ x.visit = v ∧ x.sweep = k ∧ x.position = i.val ∧
      (∀ y ∈ l', ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due) ∧ s'.queue.val = s.queue.val ∧
      if b then Now a us start reg told place pl G t s' live l' ∧ x.member < a.base.order.rank.val.length ∧ To a.base.order v x.member ∧
          (q.entry.entry.dup = ok true → ∀ y ∈ live, y ∉ reg → Provides q.demand.ref.key y → ∀ n, a.member n = some y → starts a n ≠ starts a x.member) ∧
          s'.chosen.visit = v
      else ∃ l2, Now a us start reg told place pl G t s' live l2 ∧ Fewer live reg l l2 ∧ ∀ result, Replay (wide a start reg us place) live (l2.map (item a start reg us place pl)) result →
        Replay (wide a start reg us place) live (l.map (item a start reg us place pl)) result := by
  obtain ⟨⟨w,qs,qs',pop,q1,q2,run⟩,e1,e2,e3⟩ := turn
  obtain ⟨stop,go⟩ := ScanTurn.turn_exact seat.placed now.held
  have ne : l.map Prod.fst ≠ [] := fun e => by
    obtain ⟨u,h⟩ := stop e
    cases ok_inj (h.symm.trans pop)
  obtain ⟨x,rest,i',u,h,at_,split_,held,least,_⟩ := go ne
  cases ok_inj (h.symm.trans pop)
  obtain ⟨q,l',perm,rest_⟩ := pick_pair split_
  have mine := now.each (x,q) (perm.mem_iff.mpr List.mem_cons_self)
  obtain ⟨_,_,low,to_⟩ := now.held.fits x (List.mem_map.mpr ⟨(x,q),perm.mem_iff.mpr List.mem_cons_self,rfl⟩)
  have first : ∀ y ∈ l', ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due :=
    fun y my => least y.1 (rest_.mem_iff.mpr (List.mem_map_of_mem my))
  obtain ⟨same,kept,hw,visit_,what⟩ := ScanDrop.turn_plain members (q := q.entry) (by rw [q1,at_]; exact mine.here) mine.kind (scan := { s.scan with pending := w }) now.walk run
  have queue_ : s'.queue.val = s.queue.val := by rw [q2,same,q1]
  obtain ⟨w1,g1,v1,keep⟩ := kept
  have hg : s'.chosen.group_shadows = G := (congrArg (fun c : Chosen (σ := σ) => c.group_shadows) keep).trans now.shadow
  have got_ n : ClaimStep.got s'.chosen n = ClaimStep.got s.chosen n := by rw [keep]; rfl
  obtain ⟨n,hn,number_⟩ := mine.number_
  obtain ⟨n',hn',member_⟩ := mine.provider
  cases Option.some.inj (hn.symm.trans hn')
  have small : l'.length + 1 ≤ s.queue.val.length := by
    have := perm.length_eq
    have := now.few
    simp only [List.length_cons] at *
    omega
  -- The state without this reference.
  have next (defined : ScanNames.Fine s'.scan.defined ∧ ∀ k e, a.entry k = some e → ScanNames.Has s'.scan.defined (label e) → ∃ y ∈ live, y ∉ reg ∧ Provides k y)
      {l2 : List (Spot × Slot)} (sub : ∀ y ∈ l2, y ∈ l') (short : l2.length ≤ l'.length) (held : Held a.base.order s'.scan.pending (l2.map Prod.fst)) :
      Now a us start reg told place pl G t s' live l2 := by
    refine ⟨by rw [e3]; exact now.at_,fun k e u j cl he many hu g => now.known k e u j cl he many hu ((got_ u).symm.trans g),fun k e u y he many hu my out gives => ?_,defined.1,defined.2,held,
      fun p mp => ?_,by rw [queue_]; omega,by rw [e1,queue_]; exact now.head,hg,hw,now.from_,now.kept,
      fun k e u i he two hu h => now.walks k e u i he two hu (by rw [keep] at h; exact h),fun k e u i n y he two hu my out hn py hi => ?_,by rw [keep]; exact now.scan_,
      fun p mp => now.asked p (perm.mem_iff.mpr (List.mem_cons_of_mem _ (sub p mp)))⟩
    · rw [got_]; exact now.full k e u y he many hu my out gives
    · rw [queue_]; exact now.each p (perm.mem_iff.mpr (List.mem_cons_of_mem _ (sub p mp)))
    · rw [keep]; exact now.walked k e u i n y he two hu my out hn py hi
  have fileOf : a.member x.member = some (chosen a q.user q.demand) := by rw [← number_]; exact member_
  refine ⟨x,q,l',perm,rfl,rfl,at_.symm,first,queue_,?_⟩
  rcases what with ⟨skips,rfl,pend,def_⟩ | ⟨target,ht,what⟩
  · -- The visit is skipped, and nothing needs it.
    obtain ⟨y,my,out,d,md,ed⟩ := free skips q.entry _ (by rw [at_]; exact mine.here) mine.entry
    rw [ite_eq_right (by decide)]
    exact ⟨l',next ⟨by rw [def_]; exact now.fine,by rw [def_]; exact now.names⟩ (fun _ h => h) (Nat.le_refl _) (by rw [pend]; exact held_perm held rest_),
      .first perm ⟨y,my,out,d,md,ed⟩,fun result h => drop_first perm first mine.plain (.inr ⟨y,my,out,d,md,ed⟩) h⟩
  have tnum : target.val = x.member := by
    obtain ⟨z,hz,ez⟩ := ProviderPick.index_exact n
    have : q.entry.target = ok z := by
      unfold bald_resolve_extract_queue.QueueEntry.target
      rw [hn]; simpa [lift,core.option.Option.unwrap_or] using hz
    cases ok_inj (this.symm.trans ht)
    rw [ez,number_]
  rcases what with ⟨on,rfl,drop_,_,def_⟩ | ⟨off,pend,_,stay,clear_,key,known,hk,has,yes,no⟩
  · rw [ite_eq_right (by decide)]
    obtain ⟨u',gone,left_,run',split2,held2,are,_⟩ := ScanTurn.discard_spots held target
    cases ok_inj (run'.symm.trans drop_)
    obtain ⟨g,l2,perm2,eg,left2⟩ := pick_pairs (rest_.symm.trans split2)
    have loaded : chosen a q.user q.demand ∈ live := (now.flag seated named seat fileOf).mp (by rw [← tnum]; exact on)
    have alike y (my : y ∈ g) : chosen a y.2.user y.2.demand ∈ live := by
      have ey := now.each y (perm.mem_iff.mpr (List.mem_cons_of_mem _ (perm2.mem_iff.mpr (by simp [my]))))
      have num := are y.1 (by rw [← eg]; exact List.mem_map_of_mem my)
      obtain ⟨n2,h2,num2⟩ := ey.number_
      obtain ⟨n3,h3,mem3⟩ := ey.provider
      cases Option.some.inj (h2.symm.trans h3)
      exact (now.flag seated named seat mem3).mp (by rw [num2,num]; exact on)
    have outside {q' : Slot} (st : Stands a start place q') : chosen a q'.user q'.demand ∉ reg := by
      obtain ⟨_,_,mem⟩ := st.provider
      exact seat.apart _ ((seated.members _).mpr ⟨_,mem⟩)
    have fewer : Fewer live reg l l2 := by
      refine ⟨fun p mp => perm.mem_iff.mpr (List.mem_cons_of_mem _ (perm2.mem_iff.mpr (by simp [mp]))),fun p mp => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp mp) with rfl | mp
      · exact .inr ⟨_,loaded,outside mine.toStands,mine.gives⟩
      · rcases List.mem_append.mp (perm2.mem_iff.mp mp) with mg | m2
        · have own := now.each p (perm.mem_iff.mpr (List.mem_cons_of_mem _ mp))
          exact .inr ⟨_,alike p mg,outside own.toStands,own.gives⟩
        · exact .inl m2
    refine ⟨l2,next ⟨by rw [def_]; exact now.fine,by rw [def_]; exact now.names⟩ (fun y my => perm2.mem_iff.mpr (by simp [my]))
      (by rw [perm2.length_eq]; simp) (held_perm held2 left2),fewer,fun result h => ?_⟩
    refine drop_first perm first mine.plain (.inl loaded) (.order (perm2.map _) ?_)
    rw [List.map_append]
    refine h.idle _ fun e me => ?_
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp me
    exact alike y my
  · have fineNames : ScanNames.Fine s'.scan.defined ∧ ∀ k e, a.entry k = some e → ScanNames.Has s'.scan.defined (label e) → ∃ y ∈ live, y ∉ reg ∧ Provides k y := by
      by_cases e : s.scan.visited = x.visit
      · rw [stay e]; exact ⟨now.fine,now.names⟩
      · obtain ⟨f,none_⟩ := ScanNames.clear_exact now.fine (clear_ e)
        exact ⟨f,fun k e _ h => (none_ _ h).elim⟩
    have rest' : Now a us start reg told place pl G t s' live l' := next fineNames (fun _ h => h) (Nat.le_refl _) (by rw [pend]; exact held_perm held rest_)
    cases known with
    | false =>
      obtain ⟨twice,h1,h2⟩ := no rfl
      obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact q.entry.entry
      cases ok_inj (hu.symm.trans hk)
      cases twice with
      | false =>
        rw [ite_eq_right (by decide)] at h2
        cases b with
        | false => cases h2
        | true =>
          rw [ite_eq_left rfl]
          exact ⟨rest',low,to_,(fun h => by cases ok_inj (h1.symm.trans h)),visit_ rfl⟩
      | true =>
        rw [ite_eq_left rfl] at h2
        obtain ⟨u',arch,h3,h4,h5⟩ := h2
        cases ok_inj (h3.symm.trans hu)
        have spot := ScanBehind.start_exact h4
        have in_ := ScanKeeps.walked_exact h5
        cases b with
        | true =>
          rw [ite_eq_left rfl]
          refine ⟨rest',low,to_,fun _ y my out py n hn same => ?_,visit_ rfl⟩
          have := in_.mpr (now.walked _ _ _ arch n y mine.entry h1 label_ my out hn py (by
            rw [spot,now.at_.order,same,← tnum]; rfl))
          cases this
        | false =>
          rw [ite_eq_right (by decide)]
          obtain ⟨y,my,out,d,md,ed⟩ := now.walks _ _ _ arch mine.entry h1 label_ (in_.mp rfl)
          exact ⟨l',rest',.first perm ⟨y,my,out,d,md,ed⟩,fun result h => drop_first perm first mine.plain (.inr ⟨y,my,out,d,md,ed⟩) h⟩
    | true =>
      cases yes rfl
      rw [ite_eq_right (by decide)]
      obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact q.entry.entry
      cases ok_inj (hu.symm.trans hk)
      obtain ⟨y,my,out,d,md,ed⟩ := fineNames.2 _ _ mine.entry (by rw [← label_]; exact (ScanNames.contains_exact has).mp rfl)
      exact ⟨l',rest',.first perm ⟨y,my,out,d,md,ed⟩,fun result h => drop_first perm first mine.plain (.inr ⟨y,my,out,d,md,ed⟩) h⟩

/-- What `admits` changes in the providers. -/
theorem admits_grow {c c' : Chosen (σ := σ)} {t : Table} {q : Entry} {i : Std.Usize} {b : Bool} (plain : q.upgrade_common = false)
    (run : Chosen.admits c t q i = ok (b,c')) :
    (∀ n y, ClaimStep.got c' n = some y → ClaimStep.got c n = some y ∨ (b = true ∧ q.entry.key = ok n ∧ y.1 = i)) ∧
      (∀ n, ClaimStep.got c n ≠ none → ClaimStep.got c' n ≠ none) ∧
      (b = false → several q.entry = true ∧ ∃ n y, q.entry.key = ok n ∧ ClaimStep.got c n = some y) ∧
      (b = true → several q.entry = true → ∀ n y, q.entry.key = ok n → ClaimStep.got c n = some y → y.1 = i ∨ Chosen.scan_pick t q i = ok false) := by
  obtain ⟨multi,hm,what⟩ := ClaimStep.admits_exact plain run
  have many := ok_inj ((ProviderPick.multi_exact _).symm.trans hm)
  cases multi with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at what
    obtain ⟨rfl,_,same⟩ := what
    exact ⟨fun n y h => .inl ((same n).symm.trans h),fun n h => by rw [same]; exact h,by simp,fun _ h => by rw [many] at h; cases h⟩
  | true =>
    simp only [ite_true] at what
    obtain ⟨k,hk,j,cl,there,what⟩ := what
    split at what
    · rename_i e
      subst e
      obtain ⟨rfl,_,all⟩ := what
      refine ⟨fun n y h => ?_,fun n h => ?_,by simp,fun _ _ n y hn h => ?_⟩
      · rw [all] at h
        split at h
        · rename_i e; subst e; cases h; exact .inr ⟨rfl,hk,rfl⟩
        · exact .inl h
      · rw [all]; split
        · simp
        · exact h
      · cases ok_inj (hk.symm.trans hn)
        rw [h] at there; cases there; exact .inl rfl
    · rename_i other
      obtain ⟨back,_,_,why,all⟩ := what
      have old : ClaimStep.got c k = some (j,cl) := by
        cases g : ClaimStep.got c k with
        | none => rw [g] at there; cases there; exact (other rfl).elim
        | some y => rw [g] at there; exact congrArg some there
      refine ⟨fun n y h => ?_,fun n h => ?_,fun _ => ⟨many,k,_,hk,old⟩,fun hb _ _ _ _ _ => .inr (why hb).2⟩
      · rw [all] at h
        split at h
        · rename_i e; subst e
          cases b with
          | true => cases h; exact .inr ⟨rfl,hk,rfl⟩
          | false => cases h; exact .inl old
        · exact .inl h
      · rw [all]; split
        · simp
        · exact h

/-- What is assumed about the inputs, and about the calls that no proof covers. The rows of a member name what the file defines
and needs, whether the scan reads its symbols or its prepared list. `provides` reads the rows too (`defs`). -/
structure Inputs (members : core.ops.function.Fn M Std.Usize (Option Member)) (lists : Lists (σ := σ)) (m : M) (raise : Table → Member → Table → Prop)
    (a : Archives) (start reg told : List Object) (us : List (List Shelf)) (place : Object → Place) (used : Object → Prop) : Prop where
  seated : Seated a us place
  base : Built a a.base
  distinct : Distinct a
  /-- Only members have symbols, and `defs` says which names they define. -/
  just : ∀ (i : Std.Usize) row, members.call m i = ok (some row) → ∃ o, a.member i.val = some o
  defs : ∀ (i : Std.Usize) o, a.member i.val = some o → ∀ k e (u : Std.Usize), a.entry k = some e → u.val = label e → (SegmentClaims.Defines members m i u ↔ Provides k o)
  plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false
  /-- Bald takes the entry of a reference away (`DsoShadows::hides`) if a named file behind an archive with the name serves it first (`Hid`). -/
  rows : ∀ (i : Std.Usize) o, a.member i.val = some o → ∃ row ds, members.call m i = ok (some row) ∧
    Thin (fun d => used o → ¬Served told d → ¬Hid a start reg place o d) (Hid a start reg place o) (hard o) ds ∧ ∀ listed, listOf lists i = ok listed →
    ∀ l : List Std.Usize, l.map (·.val) = ScanAppend.rowsOf row (listed.map (·.2)) → Reads a row.1 row.2.1 row.2.2 l ds
  writes : ∀ t (i : Std.Usize) o row listed es, Built a t → a.member i.val = some o → members.call m i = ok (some row) → listOf lists i = ok listed → Written t row listed es →
    (∀ p ∈ es, ∀ (u : Std.Usize) k e, p.1.key = ok u → a.entry k = some e → label e = u.val → Provides k o) ∧
    (∀ k e (u : Std.Usize), a.entry k = some e → several e = true → u.val = label e → Provides k o → ∃ p ∈ es, ScanRecord.Claims p u) ∧
    ∀ k e (u : Std.Usize), a.entry k = some e → e.dup = ok true → u.val = label e → Provides k o → ∃ p ∈ es, p.1.key = ok u ∧ p.1.dup = ok true
  raises : ∀ t live (flags flags' : Slice Bool) (i : Std.Usize) o row later, At a t live flags → a.member i.val = some o → members.call m i = ok (some row) →
    raise t row later → flags'.val = flags.val.set i.val true → At a later (live ++ [o]) flags'

/-- What Bald writes down about the named files before the scan, for the table (`told`) and in `group_shadows` (`G`). If a member hides a reference, no library has the name. -/
structure Late (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M) (a : Archives) (start reg told : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (G : Shaded) (used : Object → Prop) : Prop where
  lies : Lies a start reg us place pl
  named : Named a start reg us place told
  shades : Shades a start reg us place G used
  lanes : ∀ (i : Std.Usize) o row d, a.member i.val = some o → members.call m i = ok (some row) → d ∈ hard o → Local a row.2.1 row.2.2 d →
    ∀ e, a.entry d.ref.key = some e → definer G (label e) true = definer G (label e) false

omit [Foreign σ] [Calls σ] in
/-- If each named file comes before all archives with its names, the table has all definitions, and `group_shadows` is empty. -/
theorem Late.of_early (base : Built a a.base) (seat : Placing a start reg us place pl) (line : ScanLate.Line a start us reg [] place) (empty : G.entries = [])
    (early : ∀ d : Demand, d.upgrade = false → (∃ y, Lazy us y ∧ Offers .gnu d y) → Served reg d → Early (wide a start reg us place) d) :
    Late members m a start reg reg us place pl G used where
  lies := ⟨seat.placed,seat.file,base.within,base.ready.gnu,fun o mo out => let ⟨i,hi⟩ := line.files o (by simp [mo]) out; ⟨_,hi⟩,fun _ mp out _ z => line.differ mp out z⟩
  named := ⟨early,fun g mg _ _ has => ⟨g,(line.named g).mpr (.inl mg),has⟩,fun o mo z => seat.apart o z mo⟩
  shades := ⟨fun k e l i _ h => by simp [definer,empty] at h,fun _ d e g p _ _ _ plain late mg _ pg _ _ => (late (by
    by_cases some_ : ∃ y, Lazy us y ∧ Offers .gnu d y
    · exact early d plain some_ ⟨g,mg,(ScanLate.provides plain).mpr pg⟩
    · exact ⟨g,mg,(ScanLate.provides plain).mpr pg,.inr fun y z offer => (some_ ⟨y,z,offer⟩).elim⟩)).elim⟩
  lanes := fun _ _ _ _ _ _ _ _ _ _ => by simp [definer,empty]

/-- `note_extracted` changes nothing that later rounds decide by. -/
theorem noted_keeps {t : Table} {c c' : Chosen (σ := σ)} {scan scan' : Scan (σ := σ)} {v : Visit} {i : Std.Usize}
    (hw : ScanScript.Plain c.map_walk) (run : bald_resolve_extract_drain.note_extracted members names t c m rename scan v i = ok (c',scan')) :
    c'.providers = c.providers ∧ c'.walked = c.walked ∧ c'.group_shadows = c.group_shadows ∧ ((∃ vs, c.order = .Scan vs) → ∃ vs, c'.order = .Scan vs) ∧ ScanScript.Plain c'.map_walk ∧ scan'.pending = scan.pending ∧ scan'.defined = scan.defined ∧
      ((members.call m i = ok none ∧ c'.group_passes = c.group_passes) ∨ ∃ row, members.call m i = ok (some row) ∧
        bald_resolve_group_passes.tracking.GroupTracking.extracted names c.group_passes t (i,v) row.1 row.2.1 row.2.2 rename = ok c'.group_passes) := by
  unfold bald_resolve_extract_drain.note_extracted at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨o,back⟩,h1,run⟩ := bound run
  obtain ⟨c1,h2,run⟩ := bound run
  have same : ∃ x, c1 = back x := by
    cases o with
    | none => exact ⟨none,(ok_inj h2).symm⟩
    | some vs =>
      obtain ⟨vs1,_,h2⟩ := bound h2
      exact ⟨some vs1,(ok_inj h2).symm⟩
  obtain ⟨x,rfl⟩ := same
  have ⟨p1,p2,k1,k2,k3⟩ : (back x).providers = c.providers ∧ (back x).walked = c.walked ∧ (back x).map_walk = c.map_walk ∧ (back x).group_shadows = c.group_shadows ∧ (back x).group_passes = c.group_passes := by
    obtain ⟨_,e⟩ := PickNotes.visits_only h1 x; rw [e]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have k4 : (∃ vs, c.order = .Scan vs) → ∃ vs, (back x).order = .Scan vs := fun ⟨vs,e⟩ => by
    unfold Chosen.visits_mut at h1
    rw [e] at h1
    simp only [lift,bind_ok] at h1
    obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj h1)
    exact ⟨_,rfl⟩
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  obtain ⟨⟨at_,scan1⟩,h3,run⟩ := bound run
  have scans : scan1.pending = scan.pending ∧ scan1.defined = scan.defined := by
    cases b with
    | false => cases ok_inj h3; exact ⟨rfl,rfl⟩
    | true =>
      simp only [ite_true] at h3
      obtain ⟨⟨_,_⟩,_,h3⟩ := bound h3
      obtain ⟨⟨_,_⟩,_,h3⟩ := bound h3
      obtain ⟨_,_,h3⟩ := bound h3
      obtain ⟨_,_,h3⟩ := bound h3
      obtain ⟨_,_,h3⟩ := bound h3
      obtain ⟨_,_,h3⟩ := bound h3
      cases ok_inj h3; exact ⟨rfl,rfl⟩
  obtain ⟨r,hr,run⟩ := bound run
  cases r with
  | none =>
    cases ok_inj run
    exact ⟨p1,p2,k2,k4,by change ScanScript.Plain (back x).map_walk; rw [k1]; exact hw,scans.1,scans.2,.inl ⟨hr,k3⟩⟩
  | some row =>
    obtain ⟨r1,r2,r3⟩ := row
    obtain ⟨mw,h4,run⟩ := bound run
    obtain ⟨gt,h5,run⟩ := bound run
    cases ok_inj run
    exact ⟨p1,p2,k2,k4,ScanScript.extracted_plain (by rw [k1]; exact hw) h4,scans.1,scans.2,.inr ⟨_,hr,by rw [← k3]; exact h5⟩⟩

/-- A new reference with its visit and sweep. -/
abbrev Timed := Slot × Visit × Std.U32
def Timed.row (r : Timed) : ScanWait.Row := (r.1.entry,r.2)
noncomputable def Timed.item (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (r : Timed) : Item :=
  ⟨r.1.wait a,ScanVisits.due (wide a start reg us place).size r.2.1.pass.val r.2.2.val (place (chosen a r.1.user r.1.demand))⟩

/-- The references that wait now, and those whose member is loaded already. -/
theorem added_items (seat : Placing a start reg us place pl) {t : Table} {live tabled : List Object} {flags : Slice Bool} (at_ : At a t tabled flags) (same : ∀ o, Lazy us o → o ∈ tabled → o ∈ live) (members_ : ∀ i o, a.member i = some o → Lazy us o) {head : Nat} {rows : List ScanWait.Row} {l : List Spot}
    (h : ScanWait.Added flags head rows l) : ∀ r : List Timed, rows = r.map Timed.row → (∀ x ∈ r, Stands a start place x.1) →
      ∃ (w : List (Spot × Slot)) (idle : List Item), l = w.map Prod.fst ∧ (r.map (Timed.item a start reg us place)).Perm (idle ++ w.map (item a start reg us place pl)) ∧ (∀ e ∈ idle, e.wait.provider ∈ live) ∧
        ∀ p ∈ w, ∃ n, r[n]? = some (p.2,p.1.visit,p.1.sweep) ∧ p.1.position = head + n ∧ ∃ k, p.2.entry.member = some k ∧ number k = p.1.member := by
  have snoc {rows : List ScanWait.Row} {row : ScanWait.Row} {r : List Timed} (e : rows ++ [row] = r.map Timed.row) : ∃ r0 x, r = r0 ++ [x] ∧ rows = r0.map Timed.row ∧ row = x.row := by
    obtain ⟨r0,r1,rfl,e1,e2⟩ := List.map_eq_append_iff.mp e.symm
    obtain ⟨x,rfl,e3⟩ := List.map_eq_singleton_iff.mp e2
    exact ⟨r0,x,rfl,e1.symm,e3.symm⟩
  have number_ {q : Slot} (st : Stands a start place q) {k : Std.Usize} (target : q.entry.target = ok k) :
      ∃ n, q.entry.member = some n ∧ number n = k.val ∧ a.member k.val = some (chosen a q.user q.demand) := by
    obtain ⟨n,hn,mem⟩ := st.provider
    obtain ⟨z,hz,ez⟩ := ProviderPick.index_exact n
    have : q.entry.target = ok z := by
      unfold bald_resolve_extract_queue.QueueEntry.target
      rw [hn]; simpa [lift,core.option.Option.unwrap_or] using hz
    cases ok_inj (this.symm.trans target)
    exact ⟨n,hn,ez.symm,by rw [ez]; exact mem⟩
  induction h with
  | nil =>
    intro r e _
    cases List.map_eq_nil_iff.mp e.symm
    exact ⟨[],[],rfl,.refl _,by simp,by simp⟩
  | @loaded rows l row k _ target on ih =>
    intro r e st
    obtain ⟨r0,x,rfl,e0,rfl⟩ := snoc e
    obtain ⟨w,idle,el,perm,li,all⟩ := ih r0 e0 fun y my => st y (by simp [my])
    obtain ⟨n,_,_,mem⟩ := number_ (st x (by simp)) target
    refine ⟨w,x.item a start reg us place :: idle,el,?_,fun e me => ?_,fun p mp => ?_⟩
    · rw [List.map_append]
      exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ perm)
    · rcases List.mem_cons.mp me with rfl | me
      · exact same _ (members_ _ _ mem) ((at_.flag _ _ mem).mp on)
      · exact li e me
    · obtain ⟨n,h1,h2⟩ := all p mp
      exact ⟨n,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1,h2⟩
  | @waits rows l row k _ target off ih =>
    intro r e st
    obtain ⟨r0,x,rfl,e0,rfl⟩ := snoc e
    obtain ⟨w,idle,rfl,perm,li,all⟩ := ih r0 e0 fun y my => st y (by simp [my])
    obtain ⟨n,hn,en,mem⟩ := number_ (st x (by simp)) target
    have len : rows.length = r0.length := by rw [e0,List.length_map]
    refine ⟨w ++ [(⟨head + rows.length,k.val,x.2.1,x.2.2⟩,x.1)],idle,by simp [Timed.row],?_,li,fun p mp => ?_⟩
    · rw [List.map_append,List.map_append,← List.append_assoc]
      refine perm.append ?_
      have : Timed.item a start reg us place x = item a start reg us place pl (⟨head + rows.length,k.val,x.2.1,x.2.2⟩,x.1) := by
        unfold Timed.item item Spot.time
        rw [seat.file _ _ (at_.sub _ _ mem)]
      simp [this]
    · rcases List.mem_append.mp mp with mp | mp
      · obtain ⟨n,h1,h2⟩ := all p mp
        exact ⟨n,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1,h2⟩
      · cases List.mem_singleton.mp mp
        exact ⟨r0.length,by simp,by rw [len],n,hn,en⟩

theorem forall_zip {α β : Type} {P : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ P l r) :
    ∃ z : List (α × β), l = z.map Prod.fst ∧ r = z.map Prod.snd ∧ ∀ x ∈ z, P x.1 x.2 := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons x y _ _ one _ ih =>
    obtain ⟨z,rfl,rfl,all⟩ := ih
    refine ⟨(x,y) :: z,rfl,rfl,fun p mp => ?_⟩
    rcases List.mem_cons.mp mp with rfl | mp
    · exact one
    · exact all p mp

/-- The names of the member are written down in the claims and in the names of the visit. -/
theorem raises_exact {t : Table} {row : Member} {listed : Option Listed} {r : bald_resolve_extract_drain.OrderedRecord} {c c' : Chosen (σ := σ)} {seen seen' : Names}
    (run : ServeScan.Raises t row listed r c seen (.Ok ()) c' seen') :
    ∃ es, Written t row listed es ∧ ScanRecord.Wrotes ServeScan.writer r c seen es c' seen' := by
  cases listed with
  | none =>
    obtain ⟨ls,each,all⟩ := ScanRecord.written_exact run
    exact ⟨_,⟨ls,each,rfl⟩,all⟩
  | some p =>
    obtain ⟨defs,refs⟩ := p
    obtain ⟨ls,each,all⟩ := ScanListed.listed_exact run.2
    exact ⟨_,⟨ls,each,rfl⟩,all⟩

/-- Member `o` is loaded at `now`, and its open references wait too, but for those whose member is loaded. -/
def More (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (live : List Object) (now : Due) (o : Object) (l l' : List (Spot × Slot)) : Prop :=
  ∃ (new : List (Spot × Slot)) (idle more : List Item), l' = new ++ l ∧ LinkResolve.ThenAll (wide a start reg us place) live now o (hard o) more ∧
    more.Perm (idle ++ new.map (item a start reg us place pl)) ∧ ∀ e ∈ idle, e.wait.provider ∈ live

/-- A round that loads a member. -/
theorem load_step (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used) {t later : Table} {s1 s' : State (σ := σ)}
    {live : List Object} {x : Spot} {q : Slot} {l : List (Spot × Slot)} (now : Now a us start reg told place pl G t s1 live l)
    (mine : Stands a start place q) (gives : Provides q.demand.ref.key (chosen a q.user q.demand)) (number_ : ∃ k, q.entry.member = some k ∧ number k = x.member) (asked : ¬Early (wide a start reg us place) q.demand ∧ ¬Met (wide a start reg us place) (item a start reg us place pl (x,q)).due reg q.demand)
    (visit_ : s1.chosen.visit = x.visit)
    (after_ : q.user ∈ reg → q.user ∉ start → (place (chosen a q.user q.demand)).Lt (place q.user) → q.entry.after_provider = true)
    (clear_ : q.entry.entry.dup = ok true → ∀ y ∈ live, y ∉ reg → Provides q.demand.ref.key y → ∀ n, a.member n = some y → starts a n ≠ starts a x.member)
    (to_ : To a.base.order x.visit x.member)
    (first : ∀ y ∈ l, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due)
    (few : l.length + 1 ≤ s1.queue.val.length) (use : used (chosen a q.user q.demand))
    {i j : Std.Usize} {admitted after noted : Chosen (σ := σ)} {causes' : Causes} {queue' : alloc.vec.Vec Entry} {flags' : Slice Bool} {seen' : Names} {scan2 : Scan (σ := σ)} {q2 q3 : Slice Entry}
    (wants : q.entry.wanted t s1.flags = ok (some j)) (admits : Chosen.admits s1.chosen t q.entry j = ok (true,admitted))
    (takes : ServeScan.Takes members names lists t later m rename true q.entry j s1.queue s1.causes i s1.flags admitted s1.scan.defined (.Ok (some j)) after causes' queue' flags' seen')
    (raised : ∀ row, members.call m j = ok (some row) → raise t row later)
    (note : bald_resolve_extract_drain.note_extracted members names later after m rename { s1.scan with defined := seen' } x.visit j = ok (noted,scan2))
    (e2 : q2.val = queue'.val) (moves : bald_resolve_extract_drain.wait_for_next_visits members later m (q2,flags') scan2 (x.visit,x.sweep,i) (j,s1.head) = ok (q3,s'.scan))
    (e3 : s'.queue.val = q3.val) (h1 : s'.head.val = s'.queue.val.length) (h2 : s'.chosen = noted) (h3 : s'.flags = flags')
    (onward : ∀ d ∈ hard (chosen a q.user q.demand), ¬Hid a start reg place (chosen a q.user q.demand) d → ¬Served (tab told reg (live ++ [chosen a q.user q.demand])) d → (∃ y, Lazy us y ∧ Offers .gnu d y) →
      (place (chosen a q.user q.demand)).unit ≤ (place (chosen a (chosen a q.user q.demand) d)).unit)
    (room : s'.queue.val.length ≤ 2^32 ∧ x.visit.pass.val < Std.U32.max ∧ x.sweep.val < Std.U32.max) :
    ∃ l', Now a us start reg told place pl G later s' (live ++ [chosen a q.user q.demand]) l' ∧
      More a start reg us place pl (live ++ [chosen a q.user q.demand]) (item a start reg us place pl (x,q)).due (chosen a q.user q.demand) l l' ∧
      (j.val = x.member ∧ ∃ row, members.call m j = ok (some row) ∧ bald_resolve_group_passes.tracking.GroupTracking.extracted names s1.chosen.group_passes later (j,x.visit) row.1 row.2.1 row.2.2 rename = ok s'.chosen.group_passes) ∧ ∀ result,
      Replay (wide a start reg us place) (live ++ [chosen a q.user q.demand]) (l'.map (item a start reg us place pl)) result →
        Replay (wide a start reg us place) live (((x,q) :: l).map (item a start reg us place pl)) result := by
  generalize ho : chosen a q.user q.demand = o at *
  obtain ⟨n,hn,number_⟩ := number_
  obtain ⟨n',hn',member_⟩ := mine.provider
  cases Option.some.inj (hn.symm.trans hn')
  rw [ho] at member_
  -- The provider is the wanted member, and is not loaded yet.
  obtain ⟨res,run,shape,why⟩ := DrainChoice.wanted_exact (now.at_.bytes _ q.entry mine.entry) now.at_.plain mine.plain mine.kind (mine.seen now.at_.toBuilt) hn s1.flags (now.at_.inside _ _ member_)
  cases ok_inj (run.symm.trans wants)
  obtain ⟨j',ej,num⟩ := shape.resolve_left (by simp)
  cases ej
  have fits : ¬((q.entry.blocked = true ∨ ((q.entry.after_provider = true ∨ q.entry.expression = true) ∧ Served (tab told reg live) q.demand)) ∨ s1.flags.val[number n]? = some true) :=
    fun h => by cases why.mpr h
  have at_j : a.member j.val = some o := by rw [num]; exact member_
  have new_ : o ∉ live := fun h => fits (.inr ((now.flag w.seated late.named seat member_).mpr h))
  have lazy_ : Lazy us o := (w.seated.members o).mpr ⟨_,at_j⟩
  have flat : ∀ d ∈ hard o, d.upgrade = false := fun d md => w.plain o lazy_ d (List.mem_filter.mp md).1
  obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact q.entry.entry
  obtain ⟨grow,stay,_,first_⟩ := admits_grow mine.kind admits
  have outside : o ∉ reg := seat.apart _ lazy_
  -- No member before the provider has the name.
  have granted : several q.entry.entry = true → ∀ y ∈ live, y ∉ reg → Provides q.demand.ref.key y → (place o).Lt (place y) := by
    intro many y my far py
    cases g : ClaimStep.got s1.chosen u with
    | none => exact (now.full _ _ _ y mine.entry many label_ my far py g).elim
    | some z =>
      obtain ⟨z1,z2⟩ := z
      rcases first_ rfl many u _ hu g with e | pick
      · obtain ⟨p,hp,_,lp⟩ := now.known _ _ u _ _ mine.entry many label_ g
        have e : z1 = j := e
        subst e
        rw [at_j] at hp; cases hp
        exact (new_ lp).elim
      · obtain ⟨iy,hy⟩ := (w.seated.members y).mp ((now.from_ y my).resolve_left far)
        have le := leads_exact now.at_.toBuilt q.entry j _ mine.entry many mine.kind pick iy ⟨y,hy,py⟩
        refine (w.seated.index j.val iy o y (now.at_.sub _ _ at_j) (now.at_.sub _ _ hy)).mp (Nat.lt_of_le_of_ne le fun e => ?_)
        rw [← e,at_j] at hy; cases hy
        exact new_ my
  rcases takes.what with ⟨none_,_⟩ | ⟨row,symbols,marks,noted0,cause,before,listed,archive,claim,res,recorded,note0,cause_,hl,archive_,_,raise_,rest⟩
  · obtain ⟨row,_,hr,_⟩ := w.rows _ _ at_j
    rw [hr] at none_; cases ok_inj none_
  cases res with
  | Err e => obtain ⟨_,h⟩ := rest; cases h
  | Ok u0 =>
  cases u0
  obtain ⟨commons,r,I,rows,it,rl,eafter,given,vals,run_,_⟩ := rest
  subst eafter
  obtain ⟨es,wrote,wrotes⟩ := raises_exact raise_
  obtain ⟨sound,complete,marked⟩ := w.writes _ _ _ _ _ _ now.at_.toBuilt at_j symbols hl wrote
  obtain ⟨p1,_⟩ := noted_same note0
  obtain ⟨p2,_⟩ := caused_same cause_
  have providers n : ClaimStep.got before n = ClaimStep.got admitted n := by unfold ClaimStep.got; rw [p2,p1]
  obtain ⟨fine,named,walks_,gots,_⟩ := ScanRecord.member_exact now.fine wrotes
  have track : ScanKeeps.Same s1.chosen recorded :=
    ((((ScanKeeps.admits_keeps mine.kind admits).1.trans (d := { admitted with triggers := marks }) ⟨rfl,rfl,rfl,rfl,rfl⟩).trans (ScanKeeps.noted note0)).trans (ScanKeeps.caused cause_)).trans (ScanKeeps.writes_keep wrotes)
  obtain ⟨p3,p4,hg,scanned,hw,pend,defd,notes_⟩ := noted_keeps (by change ScanScript.Plain recorded.map_walk; rw [track.1]; exact now.walk) note
  have hg : noted.group_shadows = G := hg.trans (track.2.1.trans now.shadow)
  have got_ n : ClaimStep.got s'.chosen n = ClaimStep.got recorded n := by unfold ClaimStep.got; rw [h2,p3]
  have walked_ : before.walked = s1.chosen.walked := by
    have e1 := (ScanKeeps.admits_keeps mine.kind admits).2
    obtain ⟨_,_,_,e2⟩ := PickNotes.noted_only note0
    obtain ⟨_,e3⟩ := PickNotes.caused_only cause_
    rw [e3,e2]; exact e1
  obtain ⟨row',ds,hr,thin1,reads⟩ := w.rows _ _ at_j
  cases Option.some.inj (ok_inj (hr.symm.trans symbols))
  have at' := w.raises _ _ _ flags' _ _ _ _ now.at_ at_j symbols (raised _ symbols) takes.flag
  rw [← tab_add outside] at at'
  obtain ⟨entries',causes1,new,es',e,all,thin2,adds⟩ := rows_thin names rows (own := fun _ => none) given (reads _ hl _ vals)
    (fun _ _ e h => (at'.shared _ e h).mp) (fun _ _ _ _ _ _ _ h => by cases h) run_
  cases e
  have fo := now.at_.sub _ _ at_j
  have ej : j.val = x.member := by rw [num,number_]
  -- The visit in which the member is loaded.
  have here_ : recorded.visit = x.visit := track.2.2.2.1.trans visit_
  have scan_ : ∃ vs, recorded.order = .Scan vs := by rw [track.2.2.2.2]; exact now.scan_
  have toward : To a.base.order recorded.visit j.val := by rw [here_,ej]; exact to_
  have shades := late.shades
  rw [← now.shadow,← track.2.1] at shades
  have lanes : ∀ d ∈ hard o, Local a row.2.1 row.2.2 d → ∀ e, a.entry d.ref.key = some e → definer recorded.group_shadows (label e) true = definer recorded.group_shadows (label e) false := fun d hd => by
    rw [track.2.1,now.shadow]
    exact late.lanes _ _ _ d at_j symbols hd
  have turn_ : (item a start reg us place pl (x,q)).due = ScanVisits.due (wide a start reg us place).size recorded.visit.pass.val x.sweep.val (place o) := by
    show Spot.time _ _ x = _
    unfold Spot.time
    rw [here_,← ej,seat.file _ _ fo]
  have keeps : ∀ o' ∈ reg, o' ∈ live ++ [o] := fun _ m => List.mem_append_left _ (now.kept _ m)
  have thin := (thin1.imp fun _ k => k use).trans thin2
  have ahead_ d (hd : d ∈ hard o) (k : (¬Served told d → ¬Hid a start reg place o d) ∧ (Unasked a later d ∨ Told a later recorded j row.2.1 row.2.2 false d))
      (op : ¬Served (tab told reg (live ++ [o])) d) (some_ : ∃ y, Lazy us y ∧ Offers .gnu d y) : (place o).unit ≤ (place (chosen a o d)).unit :=
    onward d hd (k.1 fun h => op (tab_served.mpr (.inl h))) op some_
  have late_ d (hd : d ∈ hard o) (k : (¬Served told d → ¬Hid a start reg place o d) ∧ (Unasked a later d ∨ Told a later recorded j row.2.1 row.2.2 false d))
      (op : ¬Served (tab told reg (live ++ [o])) d) (some_ : ∃ y, Lazy us y ∧ Offers .gnu d y) : ¬Early (wide a start reg us place) d := fun early => by
    have closed : ¬Served told d := fun h => op (tab_served.mpr (.inl h))
    have own := ScanLate.chosen_lazy w.seated w.base fo some_
    exact (ScanLate.early_hid late.named (flat d hd) ⟨own.1,(ScanLate.offers_ (flat d hd)).mpr own.2⟩ early).elim closed (k.1 closed)
  have unread d (hd : d ∈ hard o) (k : (¬Served told d → ¬Hid a start reg place o d) ∧ (Unasked a later d ∨ Told a later recorded j row.2.1 row.2.2 false d))
      (op : ¬Served (tab told reg (live ++ [o])) d) (some_ : ∃ y, Lazy us y ∧ Offers .gnu d y) :
      ¬Met (wide a start reg us place) ((item a start reg us place pl (x,q)).due.next ((wide a start reg us place).size (place (chosen a o d)).unit) (place (chosen a o d))) reg d := by
    rw [turn_]
    exact ScanLate.kept_unread late.lies w.seated at' shades scan_ at_j use hd toward (lanes d hd) (flat d hd) some_
      (ScanLate.chosen_lazy w.seated w.base fo some_).1 (ahead_ d hd k op some_) (late_ d hd k op some_) (k.1 fun h => op (tab_served.mpr (.inl h))) k.2 op
  obtain ⟨more,then_,perm,news⟩ := ScanAsks.appended_then (start := start) (reg := reg) w.seated late.named at' at_j thin flat ahead_ (item a start reg us place pl (x,q)).due
    (by rw [turn_]; rfl) late_ unread (fun d hd h => by
      rw [turn_]
      exact ScanLate.cut_skips late.lies w.seated keeps at' shades scan_ at_j toward (lanes d hd) (flat d hd) (fun h => (ScanLate.chosen_lazy w.seated w.base fo h).1) h) adds
  have defined_ : s'.scan.defined = seen' := (ScanWait.waits_names (σ := σ) members m x.visit x.sweep j moves).trans defd
  -- The time of each new reference.
  obtain ⟨timed,each,eq3,queued⟩ := ScanWait.waits_exact (σ := σ) members m x.visit x.sweep j moves
  have order_ : later.order = a.base.order := at'.order
  have tail : q2.val.drop s1.head.val = new.map Slot.entry := by rw [e2,all,now.head]; simp
  have front : q2.val.take s1.head.val = s1.queue.val := by rw [e2,all,now.head]; simp
  rw [tail,List.forall₂_map_left_iff] at each
  obtain ⟨z,ez,er,both⟩ := forall_zip each
  have pj : pl j.val = place o := seat.file _ _ (now.at_.sub _ _ at_j)
  have here : To a.base.order x.visit j.val := by rw [ej]; exact to_
  have time : ∀ p ∈ z, (Fresh a j o p.1 ∧ p.1.demand ∈ hard o ∧ ((¬Served told p.1.demand → ¬Hid a start reg place o p.1.demand) ∧
        (Unasked a later p.1.demand ∨ Told a later recorded j row.2.1 row.2.2 false p.1.demand)) ∧ ¬Served (tab told reg (live ++ [o])) p.1.demand ∧ (∃ y, Lazy us y ∧ Offers .gnu p.1.demand y)) ∧ Stands a start place ⟨o,p.1.demand,p.2.1⟩ ∧ Provides p.1.demand.ref.key (chosen a o p.1.demand) ∧
      ∃ k : Std.Usize, p.2.1.target = ok k ∧ (∃ m, p.2.1.member = some m ∧ number m = k.val) ∧ a.member k.val = some (chosen a o p.1.demand) ∧ To a.base.order p.2.2.1 k.val ∧
        ScanVisits.due (wide a start reg us place).size p.2.2.1.pass.val p.2.2.2.val (place (chosen a o p.1.demand)) =
          (ScanVisits.due (wide a start reg us place).size x.visit.pass.val x.sweep.val (place o)).next ((wide a start reg us place).size (place (chosen a o p.1.demand)).unit) (place (chosen a o p.1.demand)) := by
    intro p mp
    have mnew : p.1 ∈ new := by rw [ez]; exact List.mem_map_of_mem mp
    obtain ⟨fresh,hd,kk,open_⟩ := news _ mnew
    have run := both p mp
    rw [order_] at run
    have some_ : ∃ y, Lazy us y ∧ Offers .gnu p.1.demand y := by
      obtain ⟨c,y,_,hy,⟨d,md,ed⟩,_⟩ := w.base.pick w.seated fresh.entry (w.base.sub _ _ at_j)
      exact ⟨y,(w.seated.members _).mpr ⟨_,hy⟩,.inl (by decide),d,md,⟨ed,.inl fresh.plain⟩,.inl fresh.plain⟩
    exact ⟨⟨fresh,hd,kk,open_,some_⟩,ScanTwins.moved_exact members m w.seated w.base seat.placed seat.file seat.small seat.rowed w.just w.defs at_j fresh
      (fun ⟨d,md,ed⟩ => open_ ⟨o,tab_mem.mpr (.inr ⟨by simp,outside⟩),d,md,ed,.inl fresh.plain⟩) here (ahead_ _ hd kk open_ some_) room.2.1 room.2.2 run⟩
  -- The new references wait behind the others.
  have elen : s'.queue.val.length = s1.head.val + timed.length := by rw [e3,eq3,front,now.head]; simp
  have right : ∀ row ∈ timed, ∀ k, row.1.target = ok k → k.val < 2^32 ∧ k.val < a.base.order.rank.val.length ∧ To a.base.order row.2.1 k.val := by
    intro row mr k hk
    rw [er] at mr
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mr
    obtain ⟨_,_,_,k',h4,_,h5,h6,_⟩ := time p mp
    cases ok_inj (h4.symm.trans hk)
    have b1 := w.base.within _ _ (w.base.sub _ _ h5)
    exact ⟨Nat.lt_trans b1 seat.small,b1,h6⟩
  obtain ⟨spots,added,held⟩ := ScanWait.added_exact queued (by rw [pend]; exact now.held) (by rw [List.length_map,now.head]; omega)
    (by rw [← elen]; exact s'.queue.property) (by rw [← elen]; exact room.1) right
  have timed_ : timed = (z.map fun p => ((⟨o,p.1.demand,p.2.1⟩ : Slot),p.2.2)).map Timed.row := by
    rw [er,List.map_map]; rfl
  obtain ⟨wnew,idle2,rfl,perm2,loaded2,places⟩ := added_items seat at' (fun y ly my => ((tab_mem.mp my).resolve_left fun m => late.named.apart _ m ly).1) (fun i y h => (w.seated.members y).mpr ⟨i,h⟩) added _ timed_ fun y my => by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp my
    exact (time p mp).2.1
  have items : (z.map fun p => ((⟨o,p.1.demand,p.2.1⟩ : Slot),p.2.2)).map (Timed.item a start reg us place) = new.map (ScanAsks.later a start reg us place (item a start reg us place pl (x,q)).due) := by
    rw [ez,List.map_map,List.map_map]
    refine List.map_congr_left fun p mp => ?_
    obtain ⟨⟨fresh,_⟩,_,_,_,_,_,_,_,due_⟩ := time p mp
    unfold Function.comp Timed.item ScanAsks.later item Spot.time Slot.wait
    dsimp only
    rw [fresh.user,due_,← ej,pj]
  rw [← items] at perm
  -- The turn of a new reference, and what holds then.
  have turns p (mp : p ∈ wnew) : ¬Early (wide a start reg us place) p.2.demand ∧ ¬Met (wide a start reg us place) (item a start reg us place pl p).due reg p.2.demand := by
    obtain ⟨n,h4,_,k,h6,h7⟩ := places p mp
    obtain ⟨z0,h8,h9⟩ := List.mem_map.mp (List.mem_of_getElem? h4)
    obtain ⟨⟨_,hd,kk,op,some_⟩,_,_,k',_,⟨m',h10,h11⟩,h12,_,due_⟩ := time _ h8
    have e2 : (⟨o,z0.1.demand,z0.2.1⟩ : Slot) = p.2 := congrArg Prod.fst h9
    have e3 : z0.2.2 = (p.1.visit,p.1.sweep) := congrArg Prod.snd h9
    have ed : z0.1.demand = p.2.demand := by rw [← e2]
    have em : k'.val = p.1.member := by
      rw [← e2] at h6
      cases Option.some.inj (h10.symm.trans h6)
      exact h11.symm.trans h7
    have mine_ : (item a start reg us place pl p).due = (item a start reg us place pl (x,q)).due.next ((wide a start reg us place).size (place (chosen a o p.2.demand)).unit) (place (chosen a o p.2.demand)) := by
      rw [turn_,here_,← ed,← due_]
      show Spot.time _ _ p.1 = _
      unfold Spot.time
      rw [← em,seat.file _ _ (at'.sub _ _ h12),e3]
    rw [mine_,← ed]
    exact ⟨late_ _ hd kk op some_,unread _ hd kk op some_⟩
  refine ⟨wnew ++ l,?_,⟨wnew,idle2,more,rfl,then_,perm.trans perm2,loaded2⟩,⟨by rw [num,number_],?_⟩,fun result h => ?_⟩
  · have key_o : ∀ k e (v : Std.Usize), a.entry k = some e → several e = true → v.val = label e → ∀ y, ClaimStep.got admitted v = some y →
        ∃ p, a.member y.1.val = some p ∧ Provides k p ∧ p ∈ live ++ [o] := by
      intro k e v he many hv y g
      rcases grow v y g with old | ⟨_,hk,e1⟩
      · obtain ⟨p,hp,pp,lp⟩ := now.known k e v y.1 y.2 he many hv old
        exact ⟨p,hp,pp,List.mem_append_left _ lp⟩
      · cases ok_inj (hu.symm.trans hk)
        have : k = q.demand.ref.key := w.distinct _ _ _ _ he mine.entry (by rw [← hv,label_])
        subst this
        exact ⟨o,by rw [e1]; exact at_j,gives,by simp⟩
    refine ⟨by rw [h3]; exact at',fun k e v y cl he many hv g => ?_,fun k e v y he many hv my out py => ?_,by rw [defined_]; exact fine,fun k e he has => ?_,by rw [List.map_append]; exact held,fun p mp => ?_,?_,h1,by rw [h2]; exact hg,by rw [h2]; exact hw,fun y my => ?_,fun y my => List.mem_append_left _ (now.kept y my),
      fun k e v i he two hv h => ?_,fun k e v i n y he two hv my out hn py hi => ?_,by rw [h2]; exact scanned scan_,fun p mp => (List.mem_append.mp mp).elim (turns p) (now.asked p)⟩
    · rw [got_,gots] at g
      cases old : ClaimStep.got before v with
      | some y' =>
        rw [old] at g; cases g
        exact key_o k e v he many hv _ ((providers v).symm.trans old)
      | none =>
        rw [old] at g
        dsimp only at g
        split at g
        · rename_i some_
          obtain ⟨p,mp,claim_⟩ := some_
          cases g
          exact ⟨o,at_j,sound p mp v k e claim_.1 he hv.symm,by simp⟩
        · cases g
    · rw [got_,gots]
      cases old : ClaimStep.got before v with
      | some y' => simp
      | none =>
        dsimp only
        rcases List.mem_append.mp my with my | my
        · rw [providers] at old
          exact (stay v (now.full k e v y he many hv my out py) old).elim
        · cases List.mem_singleton.mp my
          rw [ite_eq_left (complete k e v he many hv py)]; simp
    · rw [defined_] at has
      rcases (named _).mp has with old | ⟨p,mp,key,hk,ek⟩
      · obtain ⟨y,my,py⟩ := now.names k e he old
        exact ⟨y,List.mem_append_left _ my,py⟩
      · exact ⟨o,by simp,outside,sound p mp key k e hk he ek.symm⟩
    · rcases List.mem_append.mp mp with mp | mp
      · obtain ⟨n,h4,h5,h6⟩ := places p mp
        obtain ⟨z0,h7,h8⟩ := List.mem_map.mp (List.mem_of_getElem? h4)
        obtain ⟨_,u1,u4,_⟩ := time _ h7
        have e2 : (⟨o,z0.1.demand,z0.2.1⟩ : Slot) = p.2 := congrArg Prod.fst h8
        rw [show chosen a o z0.1.demand = chosen a p.2.user p.2.demand by rw [← e2],show z0.1.demand = p.2.demand by rw [← e2]] at u4
        rw [e2] at u1
        refine { u1 with here := ?_, gives := u4, number_ := h6, after_ := fun r => ?_ }
        · rw [e3,eq3,front,h5,now.head,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,timed_,List.map_map,List.getElem?_map,h4]
          rfl
        · rw [show p.2.user = o by rw [← e2]] at r
          exact (seat.apart _ lazy_ r).elim
      · have old := now.each p mp
        refine { old with here := ?_ }
        rw [e3,eq3,front,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old.here).1]
        exact old.here
    · have := added.short
      rw [List.length_map] at this
      rw [List.length_append,elen,now.head]
      omega
    · rcases List.mem_append.mp my with my | my
      · exact now.from_ y my
      · cases List.mem_singleton.mp my; exact .inr lazy_
    · rw [h2,p4] at h
      rcases (walks_ _).mp h with old | ⟨_,p,mp,h4,_⟩
      · rw [walked_] at old
        obtain ⟨y,my,py⟩ := now.walks k e v i he two hv old
        exact ⟨y,List.mem_append_left _ my,py⟩
      · exact ⟨o,by simp,outside,sound p mp v k e h4 he hv.symm⟩
    · rw [h2,p4]
      refine (walks_ _).mpr ?_
      rcases List.mem_append.mp my with my | my
      · left; rw [walked_]; exact now.walked k e v i n y he two hv my out hn py hi
      · cases List.mem_singleton.mp my
        obtain ⟨p,mp,h4,h5⟩ := marked k e v he two hv py
        refine .inr ⟨UScalar.eq_of_val_eq ?_,p,mp,h4,h5⟩
        cases w.seated.same (w.base.sub _ _ hn) (w.base.sub _ _ at_j)
        dsimp only
        rw [hi,ScanBehind.start_exact archive_,now.at_.order]; rfl
  · rcases notes_ with ⟨no,_⟩ | ⟨row2,h4,h5⟩
    · rw [symbols] at no; cases ok_inj no
    · exact ⟨row2,h4,by rw [h2,← h5,show recorded.group_passes = s1.chosen.group_passes from track.2.2.1]⟩
  · subst ho
    refine .load (more := more) (fun f mf => ?_) new_ asked.2 (fun h => ?_)
      (fun _ r st lt ⟨y,my,is,has⟩ => if ry : y ∈ reg then asked.2 ⟨y,ry,is,has⟩ else fits (.inl (.inr ⟨.inl (after_ r st lt),tab_served.mpr (.inr ⟨y,my,ry,has⟩)⟩))) (fun _ many => ?_) then_ ?_
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
      exact first y my
    · exact absurd (mine.plain.symm.trans h) (by decide)
    · obtain ⟨e,he,many⟩ := many
      cases Option.some.inj (he.symm.trans mine.entry)
      rcases many with many | two
      · exact granted many
      · intro y my far py
        cases many : several q.entry.entry with
        | true => exact granted many y my far py
        | false =>
          exfalso
          obtain ⟨n,hn⟩ := (w.seated.members y).mp ((now.from_ y my).resolve_left far)
          refine clear_ two y my far py n hn ?_
          rw [← ej]
          exact w.base.lone mine.entry many ⟨y,hn,py⟩ ⟨_,at_j,gives⟩
    · refine .order ?_ (h.idle idle2 fun e me => loaded2 e me)
      refine (List.Perm.append_left _ (perm.trans perm2)).trans ?_
      rw [List.map_append]
      refine List.perm_append_comm.trans ?_
      simp only [List.append_assoc]
      exact .refl _
#print axioms load_step
#print axioms turn_step
#print axioms noted_keeps
#print axioms added_items

section
variable (members names lists m rename definitions raise)

/-- Rounds, one after the other. -/
inductive Rounds : Table → State (σ := σ) → Table → State (σ := σ) → Prop
  | nil {t s} : Rounds t s t s
  | cons {t s t1 s1 t2 s2} : Round members names lists m rename definitions raise t s t1 s1 → Rounds t1 s1 t2 s2 → Rounds t s t2 s2

/-- What is assumed about this run, but for `GroupPasses`. `V` holds of each state that the loop visits. No open reference leads back to an
archive that GNU ld has passed for good, and the numbers fit in 32 bits. -/
structure Quiet (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (used : Object → Prop) (V : Table → State (σ := σ) → Prop) : Prop where
  step : ∀ {t s t' s'}, V t s → Round members names lists m rename definitions raise t s t' s' → V t' s'
  onward : ∀ {t s live}, V t s → At a t live s.flags → ∀ o ∈ live, Lazy us o → ∀ d ∈ hard o, ¬Hid a start reg place o d → ¬Served live d →
    (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit
  size : ∀ {t s}, V t s → s.queue.val.length ≤ 2^32
  /-- `used` has all members that are loaded. What Bald decides about other members before the scan need not be right. -/
  used : ∀ {t s live}, V t s → At a t live s.flags → ∀ o ∈ live, Lazy us o → used o
  turns : ∀ {t s w v k i}, V t s → s.scan.pending.pop = ok (some (v,k,i),w) → v.pass.val < Std.U32.max ∧ k.val < Std.U32.max
  /-- No named file has a deferred COMMON symbol: `advance` raises it in the table, which the translation does not show. -/
  read : definitions.val = []

/-- What is assumed about this run. `GroupPasses` skips no visit that an open name needs (`open_`). -/
structure Calm (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (used : Object → Prop) (V : Table → State (σ := σ) → Prop) : Prop extends Quiet members names lists m rename definitions raise a start reg us place used V where
  open_ : ∀ {t s told live w v k i}, (∀ o ∈ told, ¬Lazy us o) → V t s → At a t (tab told reg live) s.flags → s.scan.pending.pop = ok (some (v,k,i),w) → Idle a t s live reg v k i
end

section
variable (members names m rename definitions)
/-- What a round does to the references that wait: some are gone, or the first one loads its member. `GroupPasses` notes the turn, and a loaded member. -/
def Went (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (t t' : Table) (s s' : State (σ := σ)) (v : Visit) (k : Std.U32) (i : Std.Usize)
    (live : List Object) (l : List (Spot × Slot)) (live' : List Object) (l' : List (Spot × Slot)) : Prop :=
  (live' = live ∧ Fewer live reg l l' ∧ ∃ b s1, Turn members m definitions t s v k i b s1 ∧ s'.chosen.group_passes = s1.chosen.group_passes) ∨
    ∃ x q rest, l.Perm ((x,q) :: rest) ∧ (∀ y ∈ rest, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due) ∧
      x.visit = v ∧ x.sweep = k ∧ live' = live ++ [chosen a q.user q.demand] ∧
        More a start reg us place pl live' (item a start reg us place pl (x,q)).due (chosen a q.user q.demand) rest l' ∧ ∃ s1 j, Turn members m definitions t s v k i true s1 ∧
          (j : Std.Usize).val = x.member ∧ ∃ row, members.call m j = ok (some row) ∧
            bald_resolve_group_passes.tracking.GroupTracking.extracted names s1.chosen.group_passes t' (j,v) row.1 row.2.1 row.2.2 rename = ok s'.chosen.group_passes
end

/-- One round is a step of the replay, or several that drop references to a loaded member. -/
theorem round_local (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used) {t t' : Table} {s s' : State (σ := σ)}
    {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg told place pl G t s live l) (round : Round members names lists m rename definitions raise t s t' s')
    {w0 v k i} (pop : s.scan.pending.pop = ok (some (v,k,i),w0)) (free : Idle a t s live reg v k i) (turns : v.pass.val < Std.U32.max ∧ k.val < Std.U32.max)
    (size : s'.queue.val.length ≤ 2^32) (onward : ∀ {live}, At a t' live s'.flags → ∀ o ∈ live, Lazy us o → ∀ d ∈ hard o, ¬Hid a start reg place o d → ¬Served live d → (∃ y, Lazy us y ∧ Offers .gnu d y) →
      (place o).unit ≤ (place (chosen a o d)).unit)
    (use : ∀ {live}, At a t' live s'.flags → ∀ o ∈ live, Lazy us o → used o) :
    ∃ live' l', Now a us start reg told place pl G t' s' live' l' ∧ (∃ ys, live' = live ++ ys ∧ ∀ y ∈ ys, Lazy us y) ∧ Went members names m rename definitions a start reg us place pl t t' s s' v k i live l live' l' ∧
      ∀ result, Replay (wide a start reg us place) live' (l'.map (item a start reg us place pl)) result →
        Replay (wide a start reg us place) live (l.map (item a start reg us place pl)) result := by
  have free {w v' k' i'} (h : s.scan.pending.pop = ok (some (v',k',i'),w)) : Idle a t s live reg v' k' i' := by
    cases ok_inj (pop.symm.trans h); exact free
  cases round with
  | over turn =>
    obtain ⟨_,_,_,pop',_⟩ := turn.run
    cases ok_inj (pop.symm.trans pop')
    obtain ⟨x,q,_,perm,_,_,_,first,_,rest⟩ := turn_step seat w.seated late.named now (free pop) turn
    rw [ite_eq_right (by decide)] at rest
    obtain ⟨l2,now',fewer,impl⟩ := rest
    exact ⟨live,l2,now',⟨[],by simp,by simp⟩,.inl ⟨rfl,fewer,_,_,turn,rfl⟩,impl⟩
  | @idle _ v k i q0 turn here want =>
    obtain ⟨_,_,_,pop',_⟩ := turn.run
    cases ok_inj (pop.symm.trans pop')
    obtain ⟨x,q,l',perm,_,_,at_,first,same,rest⟩ := turn_step seat w.seated late.named now (by obtain ⟨w0,_,_,pop,_⟩ := turn.run; exact free pop) turn
    rw [ite_eq_left rfl] at rest
    obtain ⟨now',_,_⟩ := rest
    have mine := now.each (x,q) (perm.mem_iff.mpr List.mem_cons_self)
    rw [same,← at_,mine.here] at here
    cases here
    have asked := now.asked (x,q) (perm.mem_iff.mpr List.mem_cons_self)
    obtain ⟨m0,_,mem0⟩ := mine.provider
    have lazy0 : Lazy us (chosen a q.user q.demand) := (w.seated.members _).mpr ⟨_,mem0⟩
    have gone : chosen a q.user q.demand ∈ live ∨ ∃ y ∈ live, y ∉ reg ∧ Provides q.demand.ref.key y := ?_
    · exact ⟨live,l',now',⟨[],by simp,by simp⟩,.inl ⟨rfl,.first perm (gone.elim (fun g => ⟨_,g,seat.apart _ lazy0,mine.gives⟩) id),_,_,turn,rfl⟩,fun result h => drop_first perm first mine.plain gone h⟩
    obtain ⟨n,hn,mem⟩ := mine.provider
    obtain ⟨res,run,_,why⟩ := DrainChoice.wanted_exact (now'.at_.bytes _ q.entry mine.entry) now'.at_.plain mine.plain mine.kind (mine.seen now'.at_.toBuilt) hn s'.flags (now'.at_.inside _ _ mem)
    cases ok_inj (run.symm.trans want)
    rcases why.mp rfl with (h | ⟨_,h⟩) | h
    · rw [mine.waits.1] at h; cases h
    · refine .inr ?_
      rcases tab_served.mp h with old | ⟨y,my,out,d,md,ed,_⟩
      · refine (asked.1 (late.named.sound _ mine.plain ⟨_,lazy0,?_⟩ old)).elim
        obtain ⟨d,md,ed⟩ := mine.gives
        exact ⟨.inl (by decide),d,md,⟨ed,.inl mine.plain⟩,.inl mine.plain⟩
      · exact ⟨y,my,out,d,md,ed⟩
    · exact .inl ((now'.flag w.seated late.named seat mem).mp h)
  | @refuse s1 v k i admitted q0 j turn here want admits =>
    obtain ⟨_,_,_,pop',_⟩ := turn.run
    cases ok_inj (pop.symm.trans pop')
    obtain ⟨x,q,l',perm,_,_,at_,first,same,rest⟩ := turn_step seat w.seated late.named now (by obtain ⟨w0,_,_,pop,_⟩ := turn.run; exact free pop) turn
    rw [ite_eq_left rfl] at rest
    obtain ⟨now',_,_⟩ := rest
    have mine := now.each (x,q) (perm.mem_iff.mpr List.mem_cons_self)
    rw [same,← at_,mine.here] at here
    cases here
    obtain ⟨grow,stay,held_,_⟩ := admits_grow mine.kind admits
    obtain ⟨many,n,y,hk,g⟩ := held_ rfl
    obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact q.entry.entry
    cases ok_inj (hu.symm.trans hk)
    obtain ⟨o,mo,⟨d,md,ed⟩,lo⟩ := now'.known _ _ _ y.1 y.2 mine.entry many label_ g
    obtain ⟨⟨k1,k2,k4,_,k5⟩,k3⟩ := ScanKeeps.admits_keeps mine.kind admits
    have far := seat.apart _ ((w.seated.members _).mpr ⟨_,mo⟩)
    refine ⟨live,l',{ now' with
      known := fun k e v j cl he many hv g => now'.known k e v j cl he many hv ((grow v _ g).resolve_right (by simp))
      full := fun k e v y he many hv my out py => stay v (now'.full k e v y he many hv my out py)
      shadow := by change admitted.group_shadows = G; rw [k2]; exact now'.shadow
      scan_ := by change ∃ vs, admitted.order = _; rw [k5]; exact now'.scan_
      walk := by change ScanScript.Plain admitted.map_walk; rw [k1]; exact now'.walk
      walks := fun k e u i he two hu h => now'.walks k e u i he two hu (by rw [← k3]; exact h)
      walked := fun k e u i n y he two hu my out hn py hi => by
        change _ ∈ admitted.walked.keys
        rw [k3]; exact now'.walked k e u i n y he two hu my out hn py hi },⟨[],by simp,by simp⟩,.inl ⟨rfl,.first perm ⟨o,lo,far,d,md,ed⟩,_,_,turn,k4⟩,
      fun result h => drop_first perm first mine.plain (.inr ⟨o,lo,far,d,md,ed⟩) h⟩
  | @load s1 v k i admitted _ after_ noted causes' queue' flags' seen' q0 j scan2 q2 q3 _ turn here want admits takes raised note e2 moves e3 h1 h2 _ h4 =>
    obtain ⟨x,q,l',perm,ev,ek,at_,first,same,rest⟩ := turn_step seat w.seated late.named now (by obtain ⟨w0,_,_,pop,_⟩ := turn.run; exact free pop) turn
    rw [ite_eq_left rfl] at rest
    obtain ⟨now',_,to_,clear_,at_visit⟩ := rest
    have mine := now.each (x,q) (perm.mem_iff.mpr List.mem_cons_self)
    rw [same,← at_,mine.here] at here
    cases here
    obtain ⟨_,_,_,pop',_⟩ := turn.run
    cases ok_inj (pop.symm.trans pop')
    subst ev
    subst ek
    have small : l'.length + 1 ≤ s1.queue.val.length := by
      have := perm.length_eq
      have := now.few
      rw [same]
      simp only [List.length_cons] at *
      omega
    have lazy_ : Lazy us (chosen a q.user q.demand) := by
      obtain ⟨n,_,mem⟩ := mine.provider
      exact (w.seated.members _).mpr ⟨_,mem⟩
    have at' : At a t' (tab told reg (live ++ [chosen a q.user q.demand])) s'.flags := by
      rw [tab_add (seat.apart _ lazy_)]
      obtain ⟨n,hn,mem⟩ := mine.provider
      obtain ⟨res,run,shape,_⟩ := DrainChoice.wanted_exact (now'.at_.bytes _ q.entry mine.entry) now'.at_.plain mine.plain mine.kind (mine.seen now'.at_.toBuilt) hn s1.flags (now'.at_.inside _ _ mem)
      cases ok_inj (run.symm.trans want)
      obtain ⟨j',ej,num⟩ := shape.resolve_left (by simp)
      cases ej
      rw [← num] at mem
      obtain ⟨row,_,symbols,_⟩ := w.rows _ _ mem
      rw [h4]
      exact w.raises _ _ _ _ _ _ _ _ now'.at_ mem symbols (raised _ symbols) takes.flag
    obtain ⟨l2,now2,more,⟨ej,row,hr,ext⟩,impl⟩ := load_step w seat late now' mine.toStands mine.gives mine.number_ (now.asked _ (perm.mem_iff.mpr List.mem_cons_self)) at_visit mine.after_ clear_ to_ first small (use at' _ (tab_mem.mpr (.inr ⟨by simp,seat.apart _ lazy_⟩)) lazy_) want admits takes raised note e2 moves e3 h1 h2 h4
      (onward at' _ (tab_mem.mpr (.inr ⟨by simp,seat.apart _ lazy_⟩)) lazy_) ⟨size,turns.1,turns.2⟩
    exact ⟨_,l2,now2,⟨_,rfl,fun y my => by cases List.mem_singleton.mp my; exact lazy_⟩,.inr ⟨x,q,l',perm,first,rfl,rfl,rfl,more,_,j,turn,ej,row,hr,ext⟩,fun result h => .order (perm.map _) (impl result h)⟩


/-- A round takes the first turn, so there is one. -/
theorem round_pops {t t' : Table} {s s' : State (σ := σ)} (round : Round members names lists m rename definitions raise t s t' s') :
    ∃ w v k i, s.scan.pending.pop = ok (some (v,k,i),w) := by
  cases round with
  | over turn => obtain ⟨w,_,_,pop,_⟩ := turn.run; exact ⟨w,_,_,_,pop⟩
  | idle turn _ _ => obtain ⟨w,_,_,pop,_⟩ := turn.run; exact ⟨w,_,_,_,pop⟩
  | refuse turn _ _ _ => obtain ⟨w,_,_,pop,_⟩ := turn.run; exact ⟨w,_,_,_,pop⟩
  | load turn => obtain ⟨w,_,_,pop,_⟩ := turn.run; exact ⟨w,_,_,_,pop⟩

theorem round_exact (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used)
    {V : Table → State (σ := σ) → Prop} (calm : Calm members names lists m rename definitions raise a start reg us place used V) {t t' : Table} {s s' : State (σ := σ)}
    {live : List Object} {l : List (Spot × Slot)} (now : Now a us start reg told place pl G t s live l) (before : V t s) (round : Round members names lists m rename definitions raise t s t' s') :
    ∃ live' l', Now a us start reg told place pl G t' s' live' l' ∧ (∃ ys, live' = live ++ ys ∧ ∀ y ∈ ys, Lazy us y) ∧ ∀ result, Replay (wide a start reg us place) live' (l'.map (item a start reg us place pl)) result →
      Replay (wide a start reg us place) live (l.map (item a start reg us place pl)) result := by
  have after := calm.step before round
  obtain ⟨_,_,_,_,pop⟩ := round_pops round
  obtain ⟨live',l',now',grown,_,impl⟩ := round_local w seat late now round pop (calm.open_ late.named.apart before now.at_ pop) (calm.turns before pop) (calm.size after) (calm.onward after) (calm.used after)
  exact ⟨live',l',now',grown,impl⟩

/-- **The loop loads what the replay loads.** At its end nothing waits, and the flags have the members that the replay ends with. -/
theorem rounds_exact (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used)
    {V : Table → State (σ := σ) → Prop} (calm : Calm members names lists m rename definitions raise a start reg us place used V) {t t' : Table} {s s' : State (σ := σ)}
    (run : Rounds members names lists m rename definitions raise t s t' s') {u} (end_ : s'.scan.pending.pop = ok (none,u)) :
    ∀ {live : List Object} {l : List (Spot × Slot)}, Now a us start reg told place pl G t s live l → V t s →
      ∃ ys, At a t' (tab told reg (live ++ ys)) s'.flags ∧ (∀ y ∈ ys, Lazy us y) ∧ Replay (wide a start reg us place) live (l.map (item a start reg us place pl)) (live ++ ys) := by
  induction run with
  | nil =>
    intro live l now _
    have none_ : l = [] := by
      by_contra ne
      obtain ⟨_,_,_,_,h,_⟩ := (ScanTurn.turn_exact seat.placed now.held).2 (by simpa using ne)
      cases ok_inj (h.symm.trans end_)
    subst none_
    exact ⟨[],by simpa using now.at_,by simp,by simpa using Replay.done⟩
  | cons one _ ih =>
    intro live l now before
    obtain ⟨live1,l1,now1,⟨y1,rfl,z1⟩,impl⟩ := round_exact w seat late calm now before one
    obtain ⟨y2,at_,z2,replay⟩ := ih end_ now1 (calm.step before one)
    rw [List.append_assoc] at at_ replay
    refine ⟨y1 ++ y2,at_,fun y my => ?_,impl _ replay⟩
    rcases List.mem_append.mp my with my | my
    · exact z1 y my
    · exact z2 y my
/-- A loaded member stays loaded. -/
theorem round_loaded {t t' : Table} {s s' : State (σ := σ)} (round : Round members names lists m rename definitions raise t s t' s') {i : Nat} (h : s.flags.val[i]? = some true) :
    s'.flags.val[i]? = some true := by
  cases round with
  | over turn => rw [turn.same.2.2]; exact h
  | idle turn _ _ => rw [turn.same.2.2]; exact h
  | refuse turn _ _ _ => rw [turn.same.2.2]; exact h
  | @load s1 _ _ _ _ _ _ _ _ _ flags' _ _ j _ _ _ _ turn _ _ _ takes _ _ _ _ _ _ _ _ e =>
    rw [e,takes.flag,turn.same.2.2,List.getElem?_set]
    have := (List.getElem?_eq_some_iff.mp h).1
    split
    · rename_i same; subst same; simp [this]
    · exact h

/-- So `used` can be the members that are loaded at the end of the run. -/
theorem rounds_used {t t' : Table} {s s' : State (σ := σ)} (run : Rounds members names lists m rename definitions raise t s t' s') (seated : Seated a us place) {live : List Object}
    (at_ : At a t live s.flags) : ∀ o ∈ live, Lazy us o → ∃ i, a.member i = some o ∧ s'.flags.val[i]? = some true := by
  intro o mo z
  obtain ⟨i,hi⟩ := (seated.members o).mp z
  have here := (at_.flag i o hi).mpr mo
  refine ⟨i,hi,?_⟩
  clear at_
  induction run with
  | nil => exact here
  | cons one _ ih => exact ih (round_loaded one here)
#print axioms rounds_used
#print axioms round_local
#print axioms round_exact
#print axioms rounds_exact
end
end ScanReplay

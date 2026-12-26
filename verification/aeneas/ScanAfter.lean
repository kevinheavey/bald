import ScanStart

/-! What one round of the scan leaves behind, whatever it decides. `Calm` asks for the states that a run can reach, and these two
theorems find them. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Provides Shelf Place Lazy demands)
namespace ScanAfter
open DrainRun DrainStep AppendRows ScanReplay
open ScanTurn (Spot Held)
open ScanVisits (ScanOrder Visit Placed To)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ServeScan (Names)
open ProviderPick (number)
open ScanTwins (Fresh)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))}
  {lists : Lists (σ := σ)} {m : M} {rename : R} {definitions : Slice bald_resolve_extract_queue.ReadDefinition} {raise : Table → Member → Table → Prop}
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg : List Object}

abbrev Tracking := bald_resolve_group_passes.tracking.GroupTracking (σ := σ)

/-- No script is in use, and no input in a group defines a name after its first provider. `G` holds of the tracker of the passes. -/
def Plain (G : Tracking (σ := σ) → Prop) (c : Chosen (σ := σ)) : Prop := ScanScript.Plain c.map_walk ∧ c.group_shadows.entries = [] ∧ G c.group_passes

variable {G : Tracking (σ := σ) → Prop}

/-- If one reference waits and its member is not loaded, then nothing waits after its turn. -/
theorem after_turn {o : ScanOrder} {size : Nat → Nat} (placed : Placed o size pl) {t : Table} {s s' : State (σ := σ)} {x : Spot} {q : Entry} {j : Std.Usize}
    {v : Visit} {k : Std.U32} {i : Std.Usize} {b : Bool} (held : Held o s.scan.pending [x]) (here : s.queue.val[x.position]? = some q) (plain : q.upgrade_common = false)
    (calm : Plain G s.chosen)
    (over_ : ∀ {c c' : Chosen (σ := σ)} {p p'} {n : Std.U128}, G c.group_passes → bald_resolve_extract_drain.pass_over t c p n = ok (c',p') → G c'.group_passes)
    (allow_ : ∀ {g g' b}, G g → bald_resolve_group_passes.tracking.GroupTracking.allows g x.visit = ok (b,g') → G g') (target : q.target = ok j) (off : s.flags.val[j.val]? = some false)
    (run : Turn members m definitions t s v k i b s') :
    v = x.visit ∧ k = x.sweep ∧ i.val = x.position ∧ Held o s'.scan.pending [] ∧ s'.queue.val = s.queue.val ∧ Plain G s'.chosen ∧
      s'.head = s.head ∧ s'.causes = s.causes ∧ s'.flags = s.flags := by
  obtain ⟨⟨w,qs,qs',pop,e1,e2,has⟩,h1,h2,h3⟩ := run
  obtain ⟨y,rest,i',u,run,at_,split_,left_,_⟩ := (ScanTurn.turn_exact placed held).2 (by simp)
  have e := ok_inj (run.symm.trans pop)
  simp only [Prod.mk.injEq,Option.some.injEq] at e
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := e
  have one : y = x ∧ rest = [] := by
    have := split_.symm
    have len := this.length_eq
    simp only [List.length_cons,List.length_nil] at len
    have none_ : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst none_
    exact ⟨by simpa using this,rfl⟩
  obtain ⟨rfl,rfl⟩ := one
  obtain ⟨same,kept,walk,what⟩ := ScanDrop.turn_plain members (q := q) (by rw [e1,at_]; exact here) plain (scan := { s.scan with pending := u }) calm.1 has
  have pending : s'.scan.pending = u := by
    rcases what with ⟨_,_,pending,_⟩ | ⟨z,target',⟨on,_⟩ | ⟨_,pending,_⟩⟩
    · exact pending
    · cases ok_inj (target.symm.trans target')
      rw [off] at on; cases on
    · exact pending
  refine ⟨rfl,rfl,at_,by rw [pending]; exact left_,by rw [e2,same,e1],⟨walk,?_,?_⟩,h1,h2,h3⟩
  · obtain ⟨_,_,_,keep⟩ := kept
    exact (congrArg (fun c : Chosen (σ := σ) => c.group_shadows.entries) keep).trans calm.2.1
  · obtain ⟨_,_,_,_,_,over,allow,_⟩ := ScanDrop.turn_passes members (q := q) (by rw [e1,at_]; exact here) plain (scan := { s.scan with pending := u }) calm.1 has
    exact allow_ (over_ calm.2.2 over) allow

/-- After member `j` is loaded, its open references are behind the others in the queue, and wait. -/
theorem after_load (w : Inputs members lists m raise a us place) {t later : Table} {live : List Object} {o : Object}
    {s1 s' : State (σ := σ)} {v : Visit} {k : Std.U32} {i j : Std.Usize} {q : Entry} {admitted after noted : Chosen (σ := σ)} {causes' queue' flags' seen'}
    {scan2 : Scan (σ := σ)} {q2 q3 : Slice Entry} (at_ : At a t live s1.flags) (at_j : a.member j.val = some o) (kind : q.upgrade_common = false) (calm : Plain G s1.chosen)
    (extracts : ∀ {g g'} {row : Member}, G g → members.call m j = ok (some row) →
      bald_resolve_group_passes.tracking.GroupTracking.extracted names g later (j,v) row.1 row.2.1 row.2.2 rename = ok g' → G g')
    (full : s1.head.val = s1.queue.val.length) (admits : Chosen.admits s1.chosen t q j = ok (true,admitted))
    (takes : ServeScan.Takes members names lists t later m rename true q j s1.queue s1.causes i s1.flags admitted s1.scan.defined (.Ok (some j)) after causes' queue' flags' seen')
    (raised : ∀ row, members.call m j = ok (some row) → raise t row later)
    (note : bald_resolve_extract_drain.note_extracted members names later after m rename { s1.scan with defined := seen' } v j = ok (noted,scan2))
    (e2 : q2.val = queue'.val) (moves : bald_resolve_extract_drain.wait_for_next_visits members later m (q2,flags') scan2 (v,k,i) (j,s1.head) = ok (q3,s'.scan))
    (e3 : s'.queue.val = q3.val) (chosen_ : s'.chosen = noted) (h4 : s'.flags = flags') :
    ∃ (new : List Slot) (timed : List ScanWait.Row), At a later (live ++ [o]) s'.flags ∧ Plain G s'.chosen ∧ Appended a later s'.flags (fun _ => none) j o (hard o) new ∧
      List.Forall₂ (fun p r => ScanWait.moved members m a.base.order v k j p.entry = ok r) new timed ∧ s'.queue.val = s1.queue.val ++ timed.map Prod.fst ∧
      ScanWait.Queued (σ := σ) s'.flags s1.head.val s1.scan.pending timed s'.scan.pending := by
  rcases takes.what with ⟨none_,_⟩ | ⟨row,symbols,marks,noted0,cause,before,listed,archive,claim,res,recorded,note0,cause_,hl,archive_,_,raise_,rest⟩
  · obtain ⟨row,hr,_⟩ := w.rows _ _ at_j
    rw [hr] at none_; cases ok_inj none_
  cases res with
  | Err e => obtain ⟨_,h⟩ := rest; cases h
  | Ok u0 =>
  obtain ⟨commons,r,I,rows,it,rl,eafter,given,vals,run_,_⟩ := rest
  subst eafter
  obtain ⟨es,wrote,wrotes⟩ := raises_exact raise_
  have track : ScanKeeps.Same s1.chosen recorded :=
    ((((ScanKeeps.admits_keeps kind admits).1.trans (d := { admitted with triggers := marks }) ⟨rfl,rfl,rfl⟩).trans (ScanKeeps.noted note0)).trans (ScanKeeps.caused cause_)).trans (ScanKeeps.writes_keep wrotes)
  obtain ⟨_,_,hg,hw,pend,_,passes⟩ := noted_keeps (by change ScanScript.Plain recorded.map_walk; rw [track.1]; exact calm.1) note
  obtain ⟨row',hr,reads⟩ := w.rows _ _ at_j
  cases Option.some.inj (ok_inj (hr.symm.trans symbols))
  have at' := w.raises _ _ _ flags' _ _ _ _ at_ at_j symbols (raised _ symbols) takes.flag
  obtain ⟨entries',causes1,new,e,all,adds⟩ := rows_exact names rows (own := fun _ => none) given (reads _ hl _ vals)
    (fun _ _ _ _ => PickNotes.unshadowed (track.2.1 ▸ calm.2.1)) (fun _ _ e h => (at'.shared _ e h).mp) (fun _ _ _ _ _ _ _ h => by cases h) run_
  cases e
  obtain ⟨timed,each,eq3,queued⟩ := ScanWait.waits_exact (σ := σ) members m v k j moves
  have tail : q2.val.drop s1.head.val = new.map Slot.entry := by rw [e2,all,full]; simp
  have front : q2.val.take s1.head.val = s1.queue.val := by rw [e2,all,full]; simp
  rw [tail,List.forall₂_map_left_iff,at'.order] at each
  subst h4
  refine ⟨new,timed,at',⟨by rw [chosen_]; exact hw,by rw [chosen_,hg]; exact track.2.1 ▸ calm.2.1,?_⟩,adds,each,by rw [e3,eq3,front],by rw [← pend]; exact queued⟩
  have still : G recorded.group_passes := by rw [track.2.2]; exact calm.2.2
  rw [chosen_]
  rcases passes with ⟨_,e⟩ | ⟨_,read_,e⟩
  · rw [e]; exact still
  · exact extracts still read_ e
#print axioms after_turn
#print axioms after_load
end ScanAfter

import GroupCalm

/-! The notes of `GroupPasses` through the rounds of the scan. -/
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
open ScanAsks (Named tab tab_mem tab_served)
open ScanLate (Line Hid)
open GroupShadow (Shaded)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg told : List Object} {G : Shaded} {used : Object → Prop}
variable {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {m : M} {rename : R}

/-- Where the inputs lie. -/
structure Laid (a : Archives) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (start reg : List Object) : Prop where
  whole : Whole (wide a start reg us place)
  placed : Placed a.base.order (wide a start reg us place).size pl
  file : ∀ i o, a.file i = some o → pl i = place o
  within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length
  sub : ∀ i o, a.member i = some o → a.file i = some o
  member : ∀ o, Lazy us o ↔ ∃ i, a.member i = some o
  found : ∀ o ∈ reg, o ∉ start → ∃ i, a.file i = some o
  begin_ : ∀ o ∈ start, o ∈ reg
  differ : ∀ p ∈ reg, p ∉ start → ∀ y, Lazy us y → (place p).unit = (place y).unit → (place p).shelf ≠ (place y).shelf

/-- A reference waits for a visit to a member. -/
def Spots (a : Archives) (l : List (Spot × Slot)) : Prop :=
  ∀ y ∈ l, To a.base.order y.1.visit y.1.member ∧ ∃ o, a.member y.1.member = some o

theorem visit_floor {v w : Visit} {s t : Std.U32} (h : ScanQueue.code v s.val ≤ ScanQueue.code w t.val) : ScanQueue.code v 0 ≤ ScanQueue.code w 0 := by
  have b : t.val < 2^32 := t.bv.isLt
  have split_ (v : Visit) : ∃ x, ∀ s, ScanQueue.code v s = x * 4294967296 + s := ⟨v.rank.val * 2^64 + v.pass.val * 2^32 + v.archive.val, fun s => by unfold ScanQueue.code; omega⟩
  obtain ⟨x, hx⟩ := split_ v
  obtain ⟨y, hy⟩ := split_ w
  rw [hx, hy] at h ⊢
  have le : x ≤ y := Nat.le_of_not_lt fun lt => by
    have := Nat.mul_le_mul_right 4294967296 (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    exact Nat.lt_irrefl _ (calc
      x * 4294967296 ≤ x * 4294967296 + s.val := Nat.le_add_right _ _
      _ ≤ y * 4294967296 + t.val := h
      _ < y * 4294967296 + 4294967296 := Nat.add_lt_add_left b _
      _ ≤ x * 4294967296 := this)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 0

/-- The notes of `g` are right for this state, up to the visit `u`. -/
structure Noted (K : Passes (σ := σ) → Notes → Option Visit → Prop) (a : Archives) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) (start reg : List Object)
    (g : Passes (σ := σ)) (live : List Object) (l : List (Spot × Slot)) (s : Notes) (u : Option Visit) (now : Due) : Prop where
  known : K g s u
  good : Good (wide a start reg us place) (Seen a start u) now live (l.map (item a start reg us place pl)) s
  upto : ∀ v, u = some v → ∀ y ∈ l, ¬ScanQueue.code y.1.visit 0 < ScanQueue.code v 0

theorem later_code (u : Option Visit) (v : Visit) : ScanQueue.code v 0 ≤ ScanQueue.code (later u v) 0 ∧ ∀ w, u = some w → ScanQueue.code w 0 ≤ ScanQueue.code (later u v) 0 := by
  unfold later
  cases u with
  | none => exact ⟨Nat.le_refl _, by simp⟩
  | some w => dsimp only; split <;> exact ⟨by omega, fun _ h => by cases h; omega⟩

theorem later_or (u : Option Visit) (v : Visit) : later u v = v ∨ u = some (later u v) := by
  unfold later
  cases u with
  | none => exact .inl rfl
  | some w => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]

/-- The files before the visit `v` are read first. -/
theorem files_order (e : Laid a us place pl start reg) {p q : Object} {i j : Nat} (hp : a.file i = some p) (hq : a.file j = some q)
    (lt : firstVisit a.base.order i < firstVisit a.base.order j) : (place p).time.Lt (place q).time := by
  obtain ⟨v, tv, pv, cv⟩ := first_code (e.within _ _ hp) e.placed.same
  obtain ⟨w, tw, pw, cw⟩ := first_code (e.within _ _ hq) e.placed.same
  have := (ScanVisits.code_order e.placed (e.within _ _ hp) (e.within _ _ hq) tv tw 0#u32 0#u32).mp (.inl (by
    change ScanQueue.code v 0 < ScanQueue.code w 0; rw [cv, cw]; exact lt))
  rw [e.file _ _ hp, e.file _ _ hq, pv, pw] at this
  simpa [due, LinkResolve.Place.time] using this

/-- `GroupPasses` is asked about a visit that no waiting reference comes before. -/
theorem Noted.allows {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg told K) (e : Laid a us place pl start reg)
    {g g' : Passes (σ := σ)} {live : List Object} {l : List (Spot × Slot)} {s : Notes} {u : Option Visit} {now : Due} (n : Noted K a us place pl start reg g live l s u now) (spots : Spots a l)
    {v : Visit} {b : Bool} (least : ∀ y ∈ l, ¬ScanQueue.code y.1.visit 0 < ScanQueue.code v 0)
    (run : bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (b,g')) :
    ∃ s' now', Noted K a us place pl start reg g' live l s' (some (later u v)) now' ∧ (now' = now ∨ ∃ p ∈ reg, Seen a start (some (later u v)) p ∧ p ∉ start ∧ now' = (place p).time) ∧
      ∀ i o, a.file i = some o → To a.base.order v i →
        (b = true ↔ s'.Made (wide a start reg us place).size (due (wide a start reg us place).size v.pass.val 0 (place o))) := by
  obtain ⟨ps, known, notes, which, order, answer⟩ := tracks.allows n.known run
  obtain ⟨up, old⟩ := later_code u v
  have bound_ y (my : y ∈ l) : ScanQueue.code (later u v) 0 ≤ ScanQueue.code y.1.visit 0 := by
    rcases later_or u v with h | h
    · rw [h]; exact Nat.le_of_not_lt (least y my)
    · exact Nat.le_of_not_lt (n.upto _ h y my)
  have mono {o} (h : Seen a start u o) : Seen a start (some (later u v)) o := h.imp_right fun ⟨w, i, hw, hi, ge⟩ => ⟨_, i, rfl, hi, fun lt => ge (Nat.lt_of_le_of_lt (old w hw) lt)⟩
  have new p (mp : p ∈ ps) := (which p.1).mp ⟨p, mp, rfl⟩
  have fresh p (mp : p ∈ ps) : p.1 ∉ start := fun h => (new p mp).2.2 (.inl h)
  obtain ⟨now', good, at_⟩ := n.good.files e.whole ps (fun p mp => by
      refine ⟨(new p mp).1, ⟨(notes p mp).defines, fun d hd some_ => ((notes p mp).asks d hd some_).imp_right fun h => h.imp_left fun h => h.on (fun o mo => n.good.kept o mo) (Due.lt_irrefl _), (notes p mp).strong⟩, fun f mf => ?_⟩
      obtain ⟨y, my, rfl⟩ := List.mem_map.mp mf
      obtain ⟨w, i, hw, hi, ge⟩ := (new p mp).2.1.resolve_left (fresh p mp)
      cases hw
      obtain ⟨to_, o, ho⟩ := spots y my
      have ho' := e.sub _ _ ho
      have := read_order e.placed e.file e.within hi (e.within _ _ ho') to_ y.1.sweep.val (by
        rw [e.file _ _ ho']; exact e.differ _ (new p mp).1 (fresh p mp) o ((e.member o).mpr ⟨_, ho⟩))
      rw [ite_eq_right (by have := bound_ y my; omega)] at this
      exact fun lt => Due.lt_irrefl _ (Due.lt_trans lt this)) order (fun p mp => (new p mp).2.2) (fun p mp q mq unseen far => by
      obtain ⟨w, i, hw, hi, ge⟩ := (new p mp).2.1.resolve_left (fresh p mp)
      cases hw
      obtain ⟨j, hj⟩ := e.found q mq fun h => unseen (.inl h)
      have still : ¬Seen a start (some (later u v)) q := fun h => by
        obtain ⟨p', mp', same⟩ := (which q).mpr ⟨mq, h, unseen⟩
        exact far p' mp' same
      have lt : ScanQueue.code (later u v) 0 < firstVisit a.base.order j := Classical.byContradiction fun h => still (.inr ⟨_, j, rfl, hj, h⟩)
      have := files_order e hi hj (by omega)
      exact fun lt => Due.lt_irrefl _ (Due.lt_trans lt this))
  refine ⟨_, now', ⟨known, good.same fun o ho => ⟨fun h => h.elim mono fun ⟨p, mp, h⟩ => h ▸ (new p mp).2.1, fun h => ?_⟩, fun w hw y my => ?_⟩, ?_, answer⟩
  · by_cases was : Seen a start u o
    · exact .inl was
    · exact .inr ((which o).mpr ⟨ho.elim id (e.begin_ o), h, was⟩)
  · cases hw; have := bound_ y my; omega
  · exact at_.imp id fun ⟨p, mp, h⟩ => ⟨p.1, (new p mp).1, (new p mp).2.1, fresh p mp, h⟩

/-- So do the visits that `has_turn` passes over before the first reference that waits. -/
theorem Noted.passes {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg told K) (e : Laid a us place pl start reg)
    {t : Table} {c c' : Chosen (σ := σ)} {passed passed' k} {live : List Object} {l : List (Spot × Slot)} {s : Notes} {u : Option Visit} {now : Due}
    (n : Noted K a us place pl start reg c.group_passes live l s u now) (spots : Spots a l) {v : Visit} {sw : Std.U32} (key : k.val = ScanQueue.code v sw.val)
    (least : ∀ y ∈ l, ScanQueue.code v sw.val ≤ ScanQueue.code y.1.visit y.1.sweep.val) (run : bald_resolve_extract_drain.pass_over t c passed k = ok (c',passed'))
    (before : ∀ w, u = some w → ScanQueue.code w 0 ≤ ScanQueue.code v 0) :
    ∃ s' u' now', Noted K a us place pl start reg c'.group_passes live l s' u' now' ∧ ∀ w, u' = some w → ScanQueue.code w 0 ≤ ScanQueue.code v 0 := by
  unfold bald_resolve_extract_drain.pass_over at run
  obtain ⟨⟨w1,g1,p1⟩,h1,run⟩ := bound run
  cases ok_inj run
  unfold bald_resolve_extract_drain.pass_over_loop at h1
  refine PartialLoop.Gives.loops (fun x => ∃ s' u' now', Noted K a us place pl start reg x.2.2 live l s' u' now' ∧ ∀ w, u' = some w → ScanQueue.code w 0 ≤ ScanQueue.code v 0)
    (post := fun y => ∃ s' u' now', Noted K a us place pl start reg y.2.1 live l s' u' now' ∧ ∀ w, u' = some w → ScanQueue.code w 0 ≤ ScanQueue.code v 0) ?_ ⟨s,u,now,n,before⟩ _ h1
  rintro ⟨p,w,g⟩ ⟨s1,u1,now1,n1,b1⟩ r step
  dsimp only at n1 step
  unfold bald_resolve_extract_drain.pass_over_loop.body at step
  obtain ⟨o,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact ⟨s1,u1,now1,n1,b1⟩
  | some key' =>
    dsimp only at step
    split at step
    · rename_i le
      obtain ⟨_,_,step⟩ := bound step
      obtain ⟨⟨x,sx⟩,h2,step⟩ := bound step
      obtain ⟨⟨_,_⟩,_,step⟩ := bound step
      obtain ⟨⟨_,_⟩,h4,step⟩ := bound step
      cases ok_inj step
      obtain ⟨x',sx',h2',ex⟩ := ScanQueue.visit_exact key'
      cases ok_inj (h2.symm.trans h2')
      have le : key'.val ≤ k.val := le
      have low : ScanQueue.code x sx.val ≤ ScanQueue.code v sw.val := by rw [ex,← key]; exact le
      obtain ⟨s2,now2,n2,_⟩ := n1.allows tracks e spots (fun y my => Nat.not_lt.mpr (visit_floor (Nat.le_trans low (least y my)))) h4
      refine ⟨s2,_,now2,n2,fun w hw => ?_⟩
      cases hw
      rcases later_or u1 x with h | h
      · rw [h]; exact visit_floor low
      · exact b1 _ h
    · cases ok_inj step; exact ⟨s1,u1,now1,n1,b1⟩

theorem code_same {v w : Visit} (h : ScanQueue.code v 0 = ScanQueue.code w 0) : v = w := (ScanTurn.code_inj (s := 0#u32) (t := 0#u32) h).1

/-- **`GroupPasses` skips no visit that the first reference needs**, unless a loaded file has its name. If `has_turn` goes on, the visit is in a pass that GNU ld makes. -/
theorem Noted.turn {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg told K) (e : Laid a us place pl start reg)
    {t : Table} {c : Chosen (σ := σ)} {passed} {live : List Object} {l : List (Spot × Slot)} {s : Notes} {u : Option Visit} {now : Due}
    (n : Noted K a us place pl start reg c.group_passes live l s u now) (spots : Spots a l) {x : Spot} {q : Slot} (mx : (x,q) ∈ l)
    (least : ∀ y ∈ l, ScanQueue.code x.visit x.sweep.val ≤ ScanQueue.code y.1.visit y.1.sweep.val)
    {k c1 passed1 b g} (h0 : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.sweep_key x.visit x.sweep = ok k) (h1 : bald_resolve_extract_drain.pass_over t c passed k = ok (c1,passed1))
    (h2 : bald_resolve_group_passes.tracking.GroupTracking.allows c1.group_passes x.visit = ok (b,g)) :
    ∃ s' now', Noted K a us place pl start reg g live l s' (some x.visit) now' ∧
      (b = true ↔ s'.Made (wide a start reg us place).size (item a start reg us place pl (x,q)).due) := by
  obtain ⟨to_,o,ho⟩ := spots _ mx
  have fo := e.sub _ _ ho
  obtain ⟨k',h0',ek⟩ := ScanQueue.sweep_exact x.visit x.sweep
  cases ok_inj (h0.symm.trans h0')
  obtain ⟨s1,u1,now1,n1,b1⟩ := n.passes tracks e spots ek least h1 fun w hw => Nat.not_lt.mp (n.upto w hw (x,q) mx)
  obtain ⟨s2,now2,n2,_,answer⟩ := n1.allows tracks e spots (fun y my => Nat.not_lt.mpr (visit_floor (least y my))) h2
  have same : later u1 x.visit = x.visit := by
    unfold later
    cases u1 with
    | none => rfl
    | some w =>
      dsimp only
      split
      · rfl
      · rename_i ge
        exact code_same (Nat.le_antisymm (b1 w rfl) (Nat.le_of_not_lt ge))
  rw [same] at n2
  refine ⟨s2,now2,n2,(answer _ o fo to_).trans ?_⟩
  have inside := e.placed.small _ (e.within _ _ fo)
  have here : (item a start reg us place pl (x,q)).due = due (wide a start reg us place).size x.visit.pass.val x.sweep.val (place o) := by
    show ScanTurn.Spot.time _ _ x = _
    unfold ScanTurn.Spot.time
    rw [e.file _ _ fo]
  rw [e.file _ _ fo] at inside
  rw [here]
  unfold Notes.Made due
  rw [pass_at inside, pass_at inside]

/-- The next look is in the unit and the pass of the reference. -/
theorem due_pass (e : Laid a us place pl start reg) {x : Spot} {q : Slot} {o : Object} (ho : a.member x.member = some o) :
    (item a start reg us place pl (x,q)).due.unit = (place o).unit ∧ pass (wide a start reg us place).size (item a start reg us place pl (x,q)).due = x.visit.pass.val ∧
      (item a start reg us place pl (x,q)).due.At ((wide a start reg us place).size (place o).unit) (place o) ∧
      (item a start reg us place pl (x,q)).due = due (wide a start reg us place).size x.visit.pass.val x.sweep.val (place o) := by
  have fo := e.sub _ _ ho
  have inside := e.placed.small _ (e.within _ _ fo)
  rw [e.file _ _ fo] at inside
  have here : (item a start reg us place pl (x,q)).due = due (wide a start reg us place).size x.visit.pass.val x.sweep.val (place o) := by
    show ScanTurn.Spot.time _ _ x = _
    unfold ScanTurn.Spot.time
    rw [e.file _ _ fo]
  rw [here]
  exact ⟨rfl,pass_at inside _ _ _,ScanVisits.due_at inside,rfl⟩

/-- A reference whose turn is not before that of `x` waits for no earlier visit. -/
theorem spot_order (e : Laid a us place pl start reg) {x y : Spot × Slot} (hx : To a.base.order x.1.visit x.1.member ∧ ∃ o, a.member x.1.member = some o)
    (hy : To a.base.order y.1.visit y.1.member ∧ ∃ o, a.member y.1.member = some o) (late : ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl x).due) :
    ScanQueue.code x.1.visit x.1.sweep.val ≤ ScanQueue.code y.1.visit y.1.sweep.val := by
  obtain ⟨tx,ox,mx⟩ := hx
  obtain ⟨ty,oy,my⟩ := hy
  exact Nat.le_of_not_lt fun lt => late ((ScanVisits.code_order e.placed (e.within _ _ (e.sub _ _ my)) (e.within _ _ (e.sub _ _ mx)) ty tx y.1.sweep x.1.sweep).mp (.inl lt))

omit [Calls σ] in
/-- References are dropped whose name a loaded member has. -/
theorem Noted.drops {K : Passes (σ := σ) → Notes → Option Visit → Prop} {g : Passes (σ := σ)} {live : List Object} {l l' : List (Spot × Slot)} {s : Notes} {u : Option Visit} {now : Due}
    (n : Noted K a us place pl start reg g live l s u now) (fewer : Fewer live reg l l') : Noted K a us place pl start reg g live l' s u now where
  known := n.known
  good := n.good.fewer (fun f mf => by
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf; exact List.mem_map_of_mem (fewer.1 y my))
    (fun f mf => by
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf; exact (fewer.2 y my).imp_left fun h => List.mem_map_of_mem h)
    (Due.lt_irrefl _) (fun p mp r => (n.good.late p mp r).1) fun f mf => by
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf; exact n.good.after _ (List.mem_map_of_mem (fewer.1 y my))
  upto v hv y my := n.upto v hv y (fewer.1 y my)

/-- The member of the first reference is loaded. -/
theorem Noted.grown {K : Passes (σ := σ) → Notes → Option Visit → Prop} (tracks : Tracks members names m rename a us place start reg told K) (e : Laid a us place pl start reg)
    {g g' : Passes (σ := σ)} {live : List Object} {l l' rest : List (Spot × Slot)} {s : Notes} {now : Due} {x : Spot} {q : Slot} {o : Object} (gives : Provides q.demand.ref.key o)
    (n : Noted K a us place pl start reg g live l s (some x.visit) now) (spots : Spots a l) (spots' : Spots a l') (perm : l.Perm ((x,q) :: rest))
    (first : ∀ y ∈ rest, ¬(item a start reg us place pl y).due.Lt (item a start reg us place pl (x,q)).due)
    (made : s.Made (wide a start reg us place).size (item a start reg us place pl (x,q)).due) (ho : a.member x.member = some o)
    (more : More a start reg us place pl (live ++ [o]) (item a start reg us place pl (x,q)).due o rest l')
    {t : Table} {flags row} {i : Std.Usize} (ei : i.val = x.member) (at_ : At a t (tab told reg (live ++ [o])) flags) (symbols : members.call m i = ok (some row))
    (run : bald_resolve_group_passes.tracking.GroupTracking.extracted names g t (i,x.visit) row.1 row.2.1 row.2.2 rename = ok g') :
    ∃ s', Noted K a us place pl start reg g' (live ++ [o]) l' s' (some x.visit) (item a start reg us place pl (x,q)).due := by
  have mx : (x,q) ∈ l := perm.mem_iff.mpr List.mem_cons_self
  obtain ⟨to_,_⟩ := spots _ mx
  have lazy_ : Lazy us o := (e.member o).mpr ⟨_,ho⟩
  obtain ⟨unit,pass_,look,here⟩ := due_pass (start := start) (reg := reg) (us := us) (q := q) e ho
  obtain ⟨es,notes,known⟩ := tracks.extracted n.known (by rw [ei]; exact ho) symbols at_ (by simp) (by rw [ei]; exact to_) run
  -- Time is that of the turn.
  have least : ∀ f ∈ l.map (item a start reg us place pl), ¬f.due.Lt (item a start reg us place pl (x,q)).due := fun f mf => by
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
    rcases List.mem_cons.mp (perm.mem_iff.mp my) with rfl | my
    · exact Due.lt_irrefl _
    · exact first y my
  have turned := n.good.fewer (now' := (item a start reg us place pl (x,q)).due) (fun _ h => h) (fun _ h => .inl h) (n.good.after _ (List.mem_map_of_mem mx)) (fun p mp r => by
    have out : p ∉ start := fun h => r (.inl h)
    obtain ⟨j,hj⟩ := e.found p mp out
    have lt : ScanQueue.code x.visit 0 < firstVisit a.base.order j := Classical.byContradiction fun h => r (.inr ⟨_,j,rfl,hj,h⟩)
    have fo := e.sub _ _ ho
    have := read_order e.placed e.file e.within hj (e.within _ _ fo) to_ x.sweep.val (by rw [e.file _ _ fo]; exact e.differ p mp out o lazy_)
    rw [ite_eq_left lt] at this
    exact fun h => Due.lt_irrefl _ (Due.lt_trans h this)) least
  obtain ⟨new,idle,items,rfl,then_,perm',loaded⟩ := more
  have loaded_ := turned.load e.whole lazy_ look made (by rw [here]; exact notes _) then_ perm' loaded
  have same : es.foldl (Notes.event (wide a start reg us place).size (due (wide a start reg us place).size x.visit.pass.val 0 (place o))) s =
      es.foldl (Notes.event (wide a start reg us place).size (item a start reg us place pl (x,q)).due) s := by
    have inside := e.whole.small o (.inr lazy_)
    exact event_same unit.symm ((pass_at inside _ _ _).trans pass_.symm) es s
  rw [same] at known
  have sub f (mf : f ∈ (new ++ rest).map (item a start reg us place pl)) : f ∈ new.map (item a start reg us place pl) ++ l.map (item a start reg us place pl) := by
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
    rcases List.mem_append.mp my with my | my
    · exact List.mem_append_left _ (List.mem_map_of_mem my)
    · exact List.mem_append_right _ (List.mem_map_of_mem (perm.mem_iff.mpr (List.mem_cons_of_mem _ my)))
  refine ⟨_,known,loaded_.fewer sub (fun f mf => ?_) (Due.lt_irrefl _) (fun p mp r => (loaded_.late p mp r).1) (fun f mf => loaded_.after f (sub f mf)),fun v hv y my => ?_⟩
  · rcases List.mem_append.mp mf with mf | mf
    · exact .inl (by rw [List.map_append]; exact List.mem_append_left _ mf)
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
      rcases List.mem_cons.mp (perm.mem_iff.mp my) with rfl | my
      · exact .inr ⟨o,by simp,e.whole.apart o lazy_,gives⟩
      · exact .inl (List.mem_map_of_mem (List.mem_append_right _ my))
  · cases hv
    exact Nat.not_lt.mpr (visit_floor (spot_order (x := (x,q)) e (spots _ mx) (spots' _ my) (loaded_.after _ (sub _ (List.mem_map_of_mem my)))))
#print axioms Noted.grown
#print axioms Noted.allows
#print axioms Noted.turn
end GroupCalm

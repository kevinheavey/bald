import ScanBehind
import DrainRun

/-! Where a new reference of a loaded member goes, if members of its archive can have the same name. The table gives the first one of the
archive. Has the scan passed it, `wait_for_next_visits` takes the next one behind the member, if there is one (`later_provider`). This is
the member that `DrainRun.chosen` names. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Offers Lazy Provides Shelf Place demands)
open PartialLoop
namespace ScanTwins
open DrainRun
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ProviderPick (number several label)
open ScanVisits (ScanOrder Placed To due rankOf startOf)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The number of a member. -/
theorem index_new {i : Std.Usize} {r} (small : i.val < 2^32 - 1) (run : bald_resolve_lazy_providers.MemberIndex.new i = ok r) : ∃ m, r = some m ∧ number m = i.val := by
  unfold bald_resolve_lazy_providers.MemberIndex.new at run
  obtain ⟨r1,h1,run⟩ := bound run
  obtain ⟨r2,go,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  cases ok_inj (go.symm.trans h1)
  obtain ⟨x,rfl,ex⟩ := yes (by scalar_tac)
  obtain ⟨o,h2,run⟩ := bound run
  cases ok_inj (show ok (some x) = ok o from h2)
  obtain ⟨cf,h3,run⟩ := bound run
  cases ok_inj (show ok (core.ops.control_flow.ControlFlow.Continue x) = ok cf from h3)
  obtain ⟨one,h4,run⟩ := bound run
  cases ok_inj h4
  obtain ⟨sum,h5,run⟩ := bound run
  unfold core.num.nonzero.NonZeroU32NonZeroU32Inner.checked_add at h5
  dsimp only at h5
  have spec := core.num.checked_add_UScalar_bv_spec 1#u32 x
  rw [show core.num.checked_add_UScalar 1#u32 x = Std.U32.checked_add 1#u32 x from rfl] at spec
  cases c : Std.U32.checked_add 1#u32 x with
  | none => rw [c] at spec; dsimp only at spec; scalar_tac
  | some z =>
    rw [c] at spec h5
    dsimp only at spec h5
    split at h5
    · simp at h5
    · cases ok_inj h5
      unfold core.option.Option.map at run
      dsimp only at run
      obtain ⟨y,h6,run⟩ := bound run
      cases ok_inj run
      cases ok_inj h6
      refine ⟨_,rfl,?_⟩
      unfold number
      dsimp only
      have := spec.2.1
      scalar_tac

/-- Two visits are compared field by field. -/
theorem visit_eq {u v : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit} {b : Bool}
    (run : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq u v = ok b) : b = true ↔ u = v := by
  obtain ⟨a,p,r⟩ := u
  obtain ⟨a',p',r'⟩ := v
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq at run
  dsimp only at run
  simp only [bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.mk.injEq]
  split at run
  · split at run
    · cases ok_inj run; simp [*]
    · cases ok_inj run; simp [*]
  · cases ok_inj run; simp [*]

/-- A reference as the member's rows give it: it goes to the member that the table picks. -/
structure Fresh (a : Archives) (i : Std.Usize) (o : Object) (q : Slot) : Prop where
  user : q.user = o
  plain : q.demand.upgrade = false
  entry : a.entry q.demand.ref.key = some q.entry.entry
  kind : q.entry.upgrade_common = false
  visible : q.entry.local = false
  waits : q.entry.blocked = false ∧ q.entry.expression = false
  late : q.entry.after_provider = false
  pick : ∃ m, q.entry.member = some m ∧ a.base.pick q.entry.entry i = ok m

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}
variable {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Member)) (members : M)

/-- **The turn of a new reference.** It leads to the chosen member, at the next time after the look at the member that makes it. -/
theorem moved_exact (s : Seated a us place) (b : Built a a.base) {size : Nat → Nat} {pl : Nat → Place} (placed : Placed a.base.order size pl)
    (file : ∀ i o, a.file i = some o → pl i = place o) (small : a.base.order.rank.val.length < 2^32)
    (row : ∀ i j n, i ≤ n → n ≤ j → j < a.base.order.rank.val.length → starts a i = starts a j → starts a n = starts a i)
    (just : ∀ (i : Std.Usize) row, inst.call members i = ok (some row) → ∃ o, a.member i.val = some o)
    (defs : ∀ (i : Std.Usize) o, a.member i.val = some o → ∀ k e (u : Std.Usize), a.entry k = some e → u.val = label e → (SegmentClaims.Defines inst members i u ↔ Provides k o))
    {j : Std.Usize} {o : Object} (here : a.member j.val = some o) {q : Slot} (fresh : Fresh a j o q) (open_ : ¬Provides q.demand.ref.key o)
    {v : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit} {t : Std.U32} (at_ : To a.base.order v j.val)
    (ahead : (place o).unit ≤ (place (chosen a o q.demand)).unit) (room : v.pass.val < Std.U32.max) (room' : t.val < Std.U32.max) {r : ScanWait.Row}
    (run : ScanWait.moved inst members a.base.order v t j q.entry = ok r) :
    Stands a start place ⟨o,q.demand,r.1⟩ ∧ Provides q.demand.ref.key (chosen a o q.demand) ∧
      ∃ k : Std.Usize, r.1.target = ok k ∧ (∃ m, r.1.member = some m ∧ number m = k.val) ∧ a.member k.val = some (chosen a o q.demand) ∧ To a.base.order r.2.1 k.val ∧
        due size r.2.1.pass.val r.2.2.val (place (chosen a o q.demand)) =
          (due size v.pass.val t.val (place o)).next (size (place (chosen a o q.demand)).unit) (place (chosen a o q.demand)) := by
  obtain ⟨m,hm,pick⟩ := fresh.pick
  obtain ⟨m',p,n,c,pick',hp,hc,chose,gm,gn,which,head,_⟩ := b.leads s fresh.entry (b.sub _ _ here)
  cases ok_inj (pick'.symm.trans pick)
  rw [chose] at ahead ⊢
  have names : Provides q.demand.ref.key c := by
    obtain ⟨y,hy,x⟩ := gn
    cases Option.some.inj (hy.symm.trans hc); exact x
  obtain ⟨z,hz,ez⟩ := ProviderPick.index_exact m
  have target : q.entry.target = ok z := by
    unfold bald_resolve_extract_queue.QueueEntry.target
    rw [hm]; simpa [lift,core.option.Option.unwrap_or] using hz
  rw [← ez] at hp gm which head
  have fo := b.sub _ _ here
  have fp := b.sub _ _ hp
  have fc := b.sub _ _ hc
  have lo := b.within _ _ fo
  have lp := b.within _ _ fp
  have lc := b.within _ _ fc
  have other : z ≠ j := fun e => by
    subst e
    obtain ⟨y,hy,x⟩ := gm
    cases Option.some.inj (hy.symm.trans here)
    exact open_ x
  have unit : (place p).unit = (place o).unit ∨ c = p := by
    rcases which with ⟨_,same⟩ | ⟨_,e⟩
    · exact .inl (s.within _ _ _ _ fp fo same)
    · subst e; exact .inr (Option.some.inj (hc.symm.trans hp))
  have up : v.rank.val ≤ rankOf a.base.order z.val := by
    have := placed.unit z.val j.val lp lo
    rw [file _ _ fp,file _ _ fo] at this
    rw [at_.1]
    rcases unit with u | rfl <;> omega
  obtain ⟨v',t',run',to',due_⟩ := ScanVisits.sweep_exact placed z j lp lo other v t at_ up room room'
  rw [file _ _ fp,file _ _ fo] at due_
  unfold ScanWait.moved at run
  rw [target] at run
  simp only [bind_ok,run',uncurry] at run
  obtain ⟨same,h1,run⟩ := bound run
  have eq_ := visit_eq h1
  -- The reference stays as it is, and the pick is the chosen member.
  have keep (r_ : r = (q.entry,v',t')) (e : n = z.val) : Stands a start place ⟨o,q.demand,r.1⟩ ∧ Provides q.demand.ref.key c ∧
      ∃ k : Std.Usize, r.1.target = ok k ∧ (∃ m, r.1.member = some m ∧ number m = k.val) ∧ a.member k.val = some c ∧ To a.base.order r.2.1 k.val ∧
        due size r.2.1.pass.val r.2.2.val (place c) = (due size v.pass.val t.val (place o)).next (size (place c).unit) (place c) := by
    subst r_
    subst e
    cases Option.some.inj (hc.symm.trans hp)
    exact ⟨⟨.inr ⟨j,fo⟩,fresh.plain,fresh.entry,fresh.kind,.inl fresh.visible,fresh.waits,⟨m,hm,by rw [← ez,chose]; exact hp⟩,fun h => by rw [fresh.late] at h; cases h⟩,names,
      z,target,⟨m,hm,ez.symm⟩,hp,to',due_⟩
  obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact q.entry.entry
  rcases which with ⟨later,own⟩ | ⟨alone,e⟩
  · rcases Nat.lt_trichotomy z.val j.val with lt | e | gt
    · -- The scan has passed the pick, which is in the same archive.
      have us := s.within _ _ _ _ fp fo own
      have ss := (s.shelf _ _ _ _ fp fo us).mp own
      have uc := s.within _ _ _ _ fc fo later.2.2.2.1
      have sc := (s.shelf _ _ _ _ fc fo uc).mp later.2.2.2.1
      have ranks {i : Nat} {y : Object} (fy : a.file i = some y) (e : (place y).unit = (place o).unit) : rankOf a.base.order i = rankOf a.base.order j.val := by
        have h1 := placed.unit i j.val (b.within _ _ fy) lo
        have h2 := placed.unit j.val i lo (b.within _ _ fy)
        rw [file _ _ fy,file _ _ fo] at h1 h2
        omega
      have slot := placed.small j.val lo
      rw [file _ _ fo] at slot
      have mod : (v.pass.val * size (place o).unit + (place o).shelf) % size (place o).unit = (place o).shelf := by
        rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt slot]
      -- So the next visit is this one.
      have now_ : v' = v := by
        have pass : v'.pass.val = v.pass.val := by
          have := congrArg LinkResolve.Due.visit due_
          unfold LinkResolve.Due.next due at this
          dsimp only at this
          rw [us,mod,ite_eq_left rfl,ite_eq_left ss,ss] at this
          exact Nat.eq_of_mul_eq_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) slot) (by dsimp only at this; omega)
        have rank : v'.rank.val = v.rank.val := by rw [to'.1,at_.1]; exact ranks fp us
        have arch : v'.archive.val = v.archive.val := by rw [to'.2,at_.2]; exact own
        obtain ⟨x1,x2,x3⟩ := v
        obtain ⟨y1,y2,y3⟩ := v'
        simp only [bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.mk.injEq]
        exact ⟨UScalar.eq_of_val_eq rank,UScalar.eq_of_val_eq pass,UScalar.eq_of_val_eq arch⟩
      rw [ite_eq_left (eq_.mpr now_),ite_eq_left (show z < j from lt)] at run
      obtain ⟨twice,h2,run⟩ := bound run
      have both : twice = true := by
        cases twice with
        | true => rfl
        | false =>
          have := b.twins _ _ fresh.entry h2 z.val n gm gn (own.trans later.2.2.2.1.symm)
          have := later.2.2.1
          omega
      subst both
      simp only [ite_true] at run
      obtain ⟨found,h3,run⟩ := bound run
      have after := ScanBehind.later_exact inst members fresh.kind hu lo h3
      have room_ : n < 2^32 := by omega
      let n' : Std.Usize := Std.Usize.ofNatCore n (by scalar_tac)
      have en : n'.val = n := Std.UScalar.ofNatCore_val_eq _
      have defn : SegmentClaims.Defines inst members n' u := (defs n' c (by rw [en]; exact hc) _ _ u fresh.entry label_).mpr names
      cases found with
      | none =>
        exfalso
        refine after n' (by rw [en]; exact later.2.2.1) (by rw [en]; exact lc) (fun x h4 h5 => ?_) defn
        rw [en] at h5
        exact row j.val n x (by omega) h5 lc later.2.2.2.1.symm
      | some x =>
        obtain ⟨h4,h5,h6,h7⟩ := after
        have same_ : x.val = n := by
          obtain ⟨y,hy⟩ := just x _ h6.choose_spec.1
          have gx : Gives a q.demand.ref.key x.val := ⟨y,hy,(defs x y hy _ _ u fresh.entry label_).mp h6⟩
          rcases Nat.lt_trichotomy x.val n with h | h | h
          · exact (later.2.2.2.2 _ h4 h h5 gx).elim
          · exact h
          · exact (h7 n' (by rw [en]; exact later.2.2.1) (by rw [en]; exact h) defn).elim
        obtain ⟨i',h8,run⟩ := bound run
        obtain ⟨mi,rfl,num⟩ := index_new (i := x) (by omega) h8
        obtain ⟨blocks,h9,run⟩ := bound run
        have free : blocks = false := by
          have near := s.back b (i := x) (j := j) (by rw [same_]; exact fc) fo
          rw [decide_eq_false (by omega)] at near
          exact (ok_inj ((MemberReference.blocks_near b.ready.gnu near).symm.trans h9)).symm
        subst free
        cases ok_inj run
        subst now_
        obtain ⟨g,hg,eg⟩ := ProviderPick.index_exact mi
        have hc' : a.member g.val = some c := by rw [eg,num,same_]; exact hc
        refine ⟨⟨.inr ⟨j,fo⟩,fresh.plain,fresh.entry,fresh.kind,.inl fresh.visible,⟨rfl,fresh.waits.2⟩,⟨mi,rfl,by rw [num,same_,chose]; exact hc⟩,fun h => ?_⟩,names,
          g,?_,⟨mi,rfl,eg.symm⟩,hc',⟨?_,?_⟩,?_⟩
        · have h : q.entry.after_provider = true := h
          rw [fresh.late] at h; cases h
        · unfold bald_resolve_extract_queue.QueueEntry.target
          simpa [lift,core.option.Option.unwrap_or] using hg
        · rw [at_.1,eg,num,same_]; exact (ranks fc uc).symm
        · rw [at_.2,eg,num,same_]; exact later.2.2.2.1.symm
        · have rows := (placed.row j.val n lo lc (ranks fc uc).symm later.2.2.2.1.symm).mp later.2.2.1
          rw [file _ _ fo,file _ _ fc] at rows
          unfold LinkResolve.Due.next due
          dsimp only
          rw [uc,mod,ite_eq_left rfl,ite_eq_left sc,ite_eq_left rows,sc]
    · exact (other (UScalar.eq_of_val_eq e)).elim
    · refine keep ?_ ?_
      · split at run
        · rw [ite_eq_right (show ¬z < j from by have : ¬z.val < j.val := by omega
                                                exact this)] at run
          exact (ok_inj run).symm
        · exact (ok_inj run).symm
      · rcases Nat.lt_trichotomy n z.val with h | h | h
        · exact (head.2 n h (later.2.2.2.1.trans own.symm) gn).elim
        · exact h
        · exact (later.2.2.2.2 _ gt h own gm).elim
  · refine keep ?_ e
    split at run
    · split at run
      · obtain ⟨twice,_,run⟩ := bound run
        cases twice with
        | false => exact (ok_inj run).symm
        | true =>
          simp only [ite_true] at run
          obtain ⟨found,h2,run⟩ := bound run
          cases found with
          | none => exact (ok_inj run).symm
          | some x =>
            exfalso
            obtain ⟨h3,h4,h5,_⟩ := ScanBehind.later_exact inst members fresh.kind hu lo h2
            obtain ⟨y,hy⟩ := just x _ h5.choose_spec.1
            obtain ⟨w,_,l⟩ := Later.find here ⟨y,hy,(defs x y hy _ _ u fresh.entry label_).mp h5⟩ h3 h4
            exact alone w l
      · exact (ok_inj run).symm
    · exact (ok_inj run).symm

#print axioms index_new
#print axioms moved_exact
end ScanTwins

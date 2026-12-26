import ClaimRows
import PickNotes

/-! Each step of the Rust drain is a step of the model `Drain`. The model was written by hand after the Rust; here the
theorems about `serial_step`, `admits`, `claim_multi_names` and `append_rows` give its cases. The owners of the names
come from the map that Rust keeps (`ownOf`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open LinkResolve (Object Demand Owners Provides Shelf Place)
namespace DrainStep
open DrainRun AppendRows ClaimStep ClaimRows
open SeedNeeds (Table Entry)
open ServeStep (Member range Takes)
open ProviderPick (number several label)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The name was picked by a reference, not claimed by a member loaded for another name. -/
def byName : Claim → Bool
  | .Picked => true
  | _ => false

/-- The owners that the map of the drain records. -/
def ownOf (a : Archives) (c : Chosen (σ := σ)) : Owners := fun k =>
  (a.entry k).bind fun e => if several e then (c.providers.entries.find? fun x => decide (label e = x.1.val)).bind fun x =>
    (a.member x.2.1.val).map fun o => (o,byName x.2.2) else none

omit [Calls σ] in
theorem own_some {a : Archives} {c : Chosen (σ := σ)} {k : Nat} {e : Name} {u : Std.Usize} (he : a.entry k = some e) (many : several e = true) (hu : u.val = label e) :
    ownOf a c k = (got c u).bind fun x => (a.member x.1.val).map fun o => (o,byName x.2) := by
  have same : (fun x : Std.Usize × (Std.Usize × Claim) => decide (label e = x.1.val)) = fun x => decide (u = x.1) := by
    funext x
    exact decide_eq_decide.2 (by rw [← hu]; exact (UScalar.eq_equiv _ _).symm)
  unfold ownOf got
  rw [he]
  simp only [Option.bind_some,many,ite_true,same]
  cases c.providers.entries.find? fun x => decide (u = x.1) <;> rfl

omit [Calls σ] in
theorem own_none {a : Archives} {c : Chosen (σ := σ)} {k : Nat} (h : ¬Several a k) : ownOf a c k = none := by
  unfold ownOf
  cases he : a.entry k with
  | none => rfl
  | some e =>
    have : several e = false := by
      cases x : several e with
      | false => rfl
      | true => exact (h ⟨e,he,x⟩).elim
    simp [this]

/-- What the map records is so: the provider is a loaded member that defines the name. -/
def Known (a : Archives) (live : List Object) (c : Chosen (σ := σ)) : Prop :=
  ∀ k e (u : Std.Usize) j cl, a.entry k = some e → several e = true → u.val = label e → got c u = some (j,cl) →
    ∃ o, a.member j.val = some o ∧ Provides k o ∧ o ∈ live

/-- Two names have two entries. -/
def Distinct (a : Archives) : Prop := ∀ k n e f, a.entry k = some e → a.entry n = some f → label e = label f → k = n

omit [Calls σ] in
theorem own_same {a : Archives} {c d : Chosen (σ := σ)} (h : ∀ n, got d n = got c n) : ownOf a d = ownOf a c := by
  funext k
  by_cases many : Several a k
  · obtain ⟨e,he,m⟩ := many
    obtain ⟨u,_,hu⟩ := ProviderPick.key_exact e
    rw [own_some he m hu,own_some he m hu,h]
  · rw [own_none many,own_none many]

/-- A member that an entry wants is not loaded yet. -/
theorem wanted_open {t : Table} {flags : Slice Bool} {q : Entry} {i : Std.Usize} (h : q.wanted t flags = ok (some i)) : flags.val[i.val]? = some false := by
  unfold bald_resolve_extract_queue.QueueEntry.wanted at h
  replace h := bound h
  obtain ⟨b,_,h⟩ := h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    replace h := bound h
    obtain ⟨cf,_,h⟩ := h
    cases cf with
    | Break r =>
      cases r with
      | none => simp [core.option.FromResidual.from_residual] at h
      | some v => exact nomatch v
    | Continue m =>
      replace h := bound h
      obtain ⟨j,_,h⟩ := h
      replace h := bound h
      obtain ⟨b1,hb,h⟩ := h
      cases b1 with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        cases ok_inj h
        unfold Slice.index_usize at hb
        split at hb
        · simp at hb
        · rename_i found
          exact (show flags.val[i.val]? = _ from found).trans (congrArg some (ok_inj hb))

section
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}

/-- `admits` says no: the model refuses, and the owners stay. `admits` may have read an older table `old_`. -/
theorem refuse_exact (s : Seated a us place) {t old_ : Table} {live : List Object} {flags : Slice Bool} {c admitted : Chosen (σ := σ)} {slot : Slot} {i : Std.Usize} {o : Object}
    (now : At a t live flags) (same_ : old_.order = a.base.order) (known : Known a live c) (entry : a.entry slot.demand.ref.key = some slot.entry.entry) (plain : slot.entry.upgrade_common = false)
    (wants : slot.entry.wanted t flags = ok (some i)) (member : a.member i.val = some o)
    (run : Chosen.admits c old_ slot.entry i = ok (false,admitted)) (silent : admitted.contested.1 = false) {queue : List Slot} {result : List Object}
    (rest : Drain a start live queue (ownOf a admitted) result) : Drain a start live (slot :: queue) (ownOf a c) result := by
  obtain ⟨multi,hm,what⟩ := admits_exact plain run
  have many := ok_inj ((ProviderPick.multi_exact _).symm.trans hm)
  cases multi with
  | false => simp at what
  | true =>
    simp only [ite_true] at what
    obtain ⟨u,hu,j,cl,there,what⟩ := what
    obtain ⟨u',hu',label_⟩ := ProviderPick.key_exact slot.entry.entry
    cases ok_inj (hu.symm.trans hu')
    split at what
    · simp at what
    · rename_i other
      obtain ⟨back,backs,report,_,names⟩ := what
      simp only [Bool.false_eq_true,ite_false] at names
      have old : got c u = some (j,cl) := by
        cases g : got c u with
        | none => rw [g] at there; cases there; exact (other rfl).elim
        | some x => rw [g] at there; exact congrArg some there
      have same : ownOf a admitted = ownOf a c := own_same fun n => by
        rw [names n]
        split
        · rename_i e; rw [e,old]
        · rfl
      rw [same] at rest
      obtain ⟨m,hj,gives,_⟩ := known _ _ u j cl entry many label_ old
      rw [silent] at report
      have back : back = true := by
        cases back with
        | true => rfl
        | false => exact absurd report (by simp)
      subst back
      rw [same_] at backs
      have differ : m ≠ o := by
        intro e
        subst e
        exact other ((UScalar.eq_equiv _ _).2 (s.same (now.sub _ _ hj) (now.sub _ _ member)))
      refine .refuse now wants member ⟨_,entry,many⟩ (m := m) (c := byName cl) ?_ differ ⟨j,i,now.sub _ _ hj,now.sub _ _ member,backs⟩ rest
      rw [own_some entry many label_,old]
      simp [hj]

/-! The two calls between `admits` and the claims change no provider and report nothing there. -/

omit [Calls σ] in
theorem noted_same {c c' : Chosen (σ := σ)} {t : Table} {q i} (h : c.note_lld_pick t q i = ok c') : c'.providers = c.providers ∧ c'.contested = c.contested := by
  obtain ⟨_,_,_,e⟩ := PickNotes.noted_only h; rw [e]; exact ⟨rfl,rfl⟩

theorem caused_same {M : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {c c' : Chosen (σ := σ)} {t i} {m : M} {p at_ x}
    (h : bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members c t i m p at_ = ok (x,c')) : c'.providers = c.providers ∧ c'.contested = c.contested := by
  obtain ⟨_,e⟩ := PickNotes.caused_only h; rw [e]; exact ⟨rfl,rfl⟩

/-- The member that the table has for a name of several archives, the one that LLD loads, is the first in the command. -/
def Leads (a : Archives) (t : Table) : Prop := ∀ (q : Entry) (i : Std.Usize) k, a.entry k = some q.entry → several q.entry = true → q.upgrade_common = false →
  Chosen.scan_pick t q i = ok false → ∀ j, DrainRun.Gives a k j → i.val ≤ j

/-- That holds for every table that was built from the archives. -/
theorem leads_exact {t : Table} (b : Built a t) : Leads a t := by
  intro q i k entry many plain run j gives
  obtain ⟨some_,one,there,_⟩ := b.listed _ _ entry
  obtain ⟨m,at_,read⟩ := ProviderPick.stored_exact there some_
  have answer : bald_resolve_lazy_table.EntryRef.first_member q.entry t = ok one.any_member :=
    (Straight.pass at_ _).trans (Straight.pass read _)
  obtain ⟨n,index,en⟩ := ProviderPick.index_exact one.any_member
  have least := b.least _ _ _ entry there j gives
  unfold Chosen.scan_pick at run
  rw [plain] at run
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨multi,h1,run⟩ := bound run
  cases ok_inj ((ProviderPick.multi_exact q.entry).symm.trans h1)
  rw [many] at run
  simp only [ite_true] at run
  obtain ⟨_,h2,run⟩ := bound run
  cases ok_inj (answer.symm.trans h2)
  obtain ⟨_,h3,run⟩ := bound run
  cases ok_inj (index.symm.trans h3)
  have same : n = i := by simpa using ok_inj run
  rw [← same,en]; exact least

/-- The rows of the member name what the file defines, for the names of several archives. -/
def Names (a : Archives) (t : Table) (s : Member) (o : Object) : Prop := ∀ rs ks, rs.map (·.val) = List.range (min s.1.val.length s.2.2.val.length) →
  Keys (σ := σ) t s rs ks → ∀ k e (u : Std.Usize), a.entry k = some e → several e = true → u.val = label e → (u ∈ ks ↔ Provides k o)

/-- `admits` says yes: the name had no owner, and now the member owns it. -/
theorem admit_exact (s : Seated a us place) (base : Built a a.base) (distinct : Distinct a) {t : Table} (leads : Leads a t) {live : List Object} {c admitted : Chosen (σ := σ)} {slot : Slot}
    {i : Std.Usize} {o : Object} (order : t.order = a.base.order) (new : o ∉ live) (known : Known a live c) (entry : a.entry slot.demand.ref.key = some slot.entry.entry)
    (plain : slot.entry.upgrade_common = false) (member : a.member i.val = some o) (gives : Provides slot.demand.ref.key o)
    (run : Chosen.admits c t slot.entry i = ok (true,admitted)) (silent : admitted.contested.1 = false) :
    (Several a slot.demand.ref.key → ownOf a c slot.demand.ref.key = none ∧ ownOf a admitted slot.demand.ref.key = some (o,true)) ∧
      (∀ k, (k ≠ slot.demand.ref.key ∨ ¬Several a k) → ownOf a admitted k = ownOf a c k) ∧ Known a (live ++ [o]) admitted := by
  obtain ⟨multi,hm,what⟩ := admits_exact plain run
  have many := ok_inj ((ProviderPick.multi_exact _).symm.trans hm)
  cases multi with
  | false =>
    simp only [Bool.false_eq_true,ite_false,true_and] at what
    obtain ⟨_,names⟩ := what
    refine ⟨?_,fun k _ => congrFun (own_same names) k,?_⟩
    · intro ⟨e,he,m⟩
      rw [entry] at he; cases he
      rw [many] at m; cases m
    · intro k e u j cl he m hu g
      rw [names] at g
      obtain ⟨p,hp,g,l⟩ := known k e u j cl he m hu g
      exact ⟨p,hp,g,List.mem_append_left _ l⟩
  | true =>
    simp only [ite_true] at what
    obtain ⟨u,hu,j,cl,there,what⟩ := what
    obtain ⟨u',hu',label_⟩ := ProviderPick.key_exact slot.entry.entry
    cases ok_inj (hu.symm.trans hu')
    have fresh : got c u = none := by
      cases g : got c u with
      | none => rfl
      | some x =>
        obtain ⟨j',cl'⟩ := x
        rw [g] at there; cases there
        obtain ⟨p,hp,pg,l⟩ := known _ _ u j cl entry many label_ g
        split at what
        · rename_i e
          subst e
          rw [member] at hp; cases hp
          exact (new l).elim
        · obtain ⟨back,backs,report,why,_⟩ := what
          rw [silent] at report
          have back : back = true := by
            cases back with
            | true => rfl
            | false => exact absurd report (by simp)
          subst back
          rw [order,s.back base (base.sub _ _ hp) (base.sub _ _ member)] at backs
          have before : (place p).unit < (place o).unit := by simpa using ok_inj backs
          have le := leads slot.entry i _ entry many plain (why trivial).2 j.val ⟨p,hp,pg⟩
          have := s.index i.val j.val o p (base.sub _ _ member) (base.sub _ _ hp)
          rcases Nat.lt_or_eq_of_le le with lt | e
          · have := this.1 lt
            unfold Place.Lt at this
            omega
          · rw [e] at member
            rw [member] at hp; cases hp
            omega
    rw [fresh] at there
    cases there
    simp only [ite_true] at what
    obtain ⟨_,_,names⟩ := what
    refine ⟨fun _ => ⟨by rw [own_some entry many label_,fresh]; rfl,?_⟩,?_,?_⟩
    · rw [own_some entry many label_,names]
      simp [member,byName]
    · intro k h
      by_cases m : Several a k
      · obtain ⟨e,he,m'⟩ := m
        obtain ⟨v,_,hv⟩ := ProviderPick.key_exact e
        have ne : v ≠ u := fun x => (h.resolve_right (not_not_intro ⟨e,he,m'⟩)) (distinct _ _ _ _ he entry (by rw [← hv,← label_,x]))
        rw [own_some he m' hv,own_some he m' hv,names,ite_eq_right ne]
      · rw [own_none m,own_none m]
    · intro k e v j cl he m hv g
      rw [names] at g
      split at g
      · rename_i x
        cases g
        have : k = slot.demand.ref.key := distinct _ _ _ _ he entry (by rw [← hv,← label_,x])
        subst this
        exact ⟨o,member,gives,by simp⟩
      · obtain ⟨p,hp,g,l⟩ := known k e v j cl he m hv g
        exact ⟨p,hp,g,List.mem_append_left _ l⟩
#print axioms leads_exact
#print axioms admit_exact

private theorem least (x : Slice Symbol) (y : Slice (Option Name)) : (core.cmp.impls.OrdUsize.min x.len y.len).val = min x.val.length y.val.length := by
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> simp_all [Slice.len]; omega

/-- What the model needs of the claims when `slot` loads the member of input `i`, which is `o`: `c` before, `admitted` once `admits` said yes, and
`after` once the member has claimed its names. -/
structure Owns (a : Archives) (live : List Object) (slot : Slot) (o : Object) (c admitted after : Chosen (σ := σ)) : Prop where
  known : Known a (live ++ [o]) after
  own : Several a slot.demand.ref.key → ownOf a c slot.demand.ref.key = none ∧ ownOf a admitted slot.demand.ref.key = some (o,true)
  others : ∀ k, (k ≠ slot.demand.ref.key ∨ ¬Several a k) → ownOf a admitted k = ownOf a c k
  taken : LinkResolve.Claimed (ownOf a admitted) o (ownOf a after)
  owned : ∀ k, Several a k → Provides k o → ownOf a after k ≠ none ∧ ∀ p, ownOf a admitted k = some (p,true) → p = o ∨ Back a p o

/-- `before` is `admitted` but for what is kept for messages, and `ks` are the names that the member claims. -/
theorem owns_exact (s : Seated a us place) (base : Built a a.base) (distinct : Distinct a) {t : Table} (leads : Leads a t) {live : List Object}
    {c admitted before claimed after : Chosen (σ := σ)} {slot : Slot} {i : Std.Usize} {o : Object} (order : t.order = a.base.order) (new : o ∉ live) (known : Known a live c)
    (entry : a.entry slot.demand.ref.key = some slot.entry.entry) (plain : slot.entry.upgrade_common = false) (member : a.member i.val = some o) (gives : Provides slot.demand.ref.key o)
    (run : Chosen.admits c t slot.entry i = ok (true,admitted)) (providers : before.providers = admitted.providers) (reported : before.contested = admitted.contested)
    {kind : Claim} {ks : List Std.Usize} (named : ∀ k e (u : Std.Usize), a.entry k = some e → several e = true → u.val = label e → (u ∈ ks ↔ Provides k o))
    (done : After t.order i kind ks before claimed) (stays : before.contested.1 = true → claimed.contested.1 = true) (silent : claimed.contested.1 = false)
    (last : ∀ n, got after n = got claimed n) : Owns a live slot o c admitted after := by
  have quiet1 : before.contested.1 = false := by
    cases x : before.contested.1 with
    | false => rfl
    | true => exact absurd (stays x) (by rw [silent]; simp)
  obtain ⟨own1,own2,known1⟩ := admit_exact s base distinct leads order new known entry plain member gives run (by rw [← reported]; exact quiet1)
  have same n : got before n = got admitted n := by unfold got; rw [providers]
  have own' : ownOf a after = ownOf a claimed := own_same last
  have report : ∀ v ∈ ks, ∀ j, got before v = some (j,.Picked) → j = i ∨ t.order.backward j i = ok true := by
    rcases done.report with h | ⟨_,h⟩
    · exact absurd h (by rw [silent]; simp)
    · exact h
  refine ⟨?_,own1,own2,?_,?_⟩
  · intro k e v j cl he m hv g
    rw [last] at g
    by_cases x : v ∈ ks
    · rw [done.first v x,same] at g
      cases old : got admitted v with
      | none =>
        rw [old] at g
        cases g
        exact ⟨o,member,(named k e v he m hv).1 x,by simp⟩
      | some y =>
        rw [old] at g
        cases g
        exact known1 k e v _ _ he m hv old
    · rw [done.keeps v x,same] at g
      exact known1 k e v _ _ he m hv g
  · intro k
    rw [own']
    by_cases m : Several a k
    · obtain ⟨e,he,m⟩ := m
      obtain ⟨v,_,hv⟩ := ProviderPick.key_exact e
      rw [own_some he m hv,own_some he m hv]
      by_cases x : v ∈ ks
      · rw [done.first v x,same]
        cases old : got admitted v with
        | none => exact .inr ⟨rfl,byName kind,by simp [member],(named k e v he m hv).1 x⟩
        | some y => exact .inl rfl
      · rw [done.keeps v x,same]; exact .inl rfl
    · rw [own_none m,own_none m]; exact .inl rfl
  · intro k ⟨e,he,m⟩ provides
    obtain ⟨v,_,hv⟩ := ProviderPick.key_exact e
    have x := (named k e v he m hv).2 provides
    rw [own',own_some he m hv,own_some he m hv,done.first v x,same]
    cases old : got admitted v with
    | none => exact ⟨by simp [member],by simp⟩
    | some y =>
      obtain ⟨j,cl⟩ := y
      obtain ⟨p,hp,_⟩ := known1 k e v j cl he m hv old
      refine ⟨by simp [hp],fun p' h => ?_⟩
      simp only [Option.bind_some,hp,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,picked⟩ := h
      have : cl = .Picked := by cases cl <;> first | rfl | exact absurd picked (by simp [byName])
      subst this
      rcases report v x j ((same v).trans old) with e | back
      · subst e; rw [member] at hp; cases hp; exact .inl rfl
      · rw [order] at back
        exact .inr ⟨j,i,base.sub _ _ hp,base.sub _ _ member,back⟩
#print axioms owns_exact

/-- **The step that loads a member is a step of the model.** `later` is the table after the names of the member are raised. The
hypotheses about the rows of the member are those of `append_rows`. -/
theorem load_exact {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))}
    (s : Seated a us place) (base : Built a a.base) (distinct : Distinct a) {t later : Table} (leads : Leads a t)
    {live : List Object} {flags flags' : Slice Bool} {c admitted after : Chosen (σ := σ)} {slot : Slot} {m : M} {rename : R} {why : Bool} {i position : Std.Usize} {o : Object}
    {queue queue' : alloc.vec.Vec Entry} {causes causes' : Causes} {row : Member}
    (now : At a t live flags) (known : Known a live c) (entry : a.entry slot.demand.ref.key = some slot.entry.entry)
    (plain : slot.entry.upgrade_common = false) (wants : slot.entry.wanted t flags = ok (some i)) (member : a.member i.val = some o) (gives : Provides slot.demand.ref.key o)
    (passed : slot.user ∈ start ∨ ¬Back a o slot.user)
    (run : Chosen.admits c t slot.entry i = ok (true,admitted))
    (takes : Takes members names t later m rename why slot.entry i queue causes position flags admitted (.Ok (some i)) after causes' queue' flags')
    (symbols : members.call m i = ok (some row)) (defs : Names (σ := σ) a t row o) (silent : after.contested.1 = false)
    (next : At a later (live ++ [o]) flags')
    (reads : ∀ rs : List Std.Usize, rs.map (·.val) = List.range (min row.1.val.length row.2.2.val.length) → Reads a row.1 row.2.1 row.2.2 rs (hard o))
    (shadow : after.group_shadows.entries = [])
    (quiet : ∀ d ∈ hard o, Quiet a later (ownOf a after) i o d) :
    ∃ new, queue'.val = queue.val ++ new.map Slot.entry ∧ Known a (live ++ [o]) after ∧ Appended a later flags' (ownOf a after) i o (hard o) new ∧ ∀ slots result,
      Drain a start (live ++ [o]) (slots ++ new) (ownOf a after) result → Drain a start live (slot :: slots) (ownOf a c) result := by
  rcases takes.what with ⟨none_,_⟩ | ⟨row',symbols',marks,noted,cause,before,claimed,raised,note,cause_,claim,_,rest⟩
  · rw [symbols] at none_; cases ok_inj none_
  cases Option.some.inj (ok_inj (symbols.symm.trans symbols'))
  cases raised with
  | Err x => obtain ⟨_,h⟩ := rest; cases h
  | Ok _ =>
    obtain ⟨commons,n,r,size,rfl,rows,_⟩ := rest
    obtain ⟨p1,r1⟩ := noted_same note
    obtain ⟨p2,r2⟩ := caused_same cause_
    have providers : before.providers = admitted.providers := p2.trans p1
    have reported : before.contested = admitted.contested := r2.trans r1
    obtain ⟨scan,rs,ks,_,rows_,keys_,done,stays⟩ := claims_exact claim
    have new_ : o ∉ live := fun l => by
      have := (now.flag _ _ member).2 l
      rw [wanted_open wants] at this; cases this
    obtain ⟨known2,own1,own2,taken,owned⟩ := owns_exact (after := ({ claimed with shared_commons := commons } : Chosen (σ := σ))) s base distinct leads now.order new_ known entry plain member gives run
      providers reported (defs rs ks rows_ keys_) done stays silent fun _ => rfl
    have count : n.val = min row.1.val.length row.2.2.val.length := by
      rw [size]
      exact least _ _
    obtain ⟨ls,given,list⟩ := range_gives n (min row.1.val.length row.2.2.val.length) 0#usize (by rw [count]; simp)
    obtain ⟨entries',causes1,new,e,all,adds⟩ := rows_exact names range given (reads ls (by rw [list,List.range_eq_range']; rfl)) (fun _ _ _ _ => PickNotes.unshadowed shadow) (fun _ _ e h => (next.shared _ e h).mp) quiet rows
    cases e
    refine ⟨new,all,known2,adds,fun slots result drain => ?_⟩
    exact .load (mid := ownOf a admitted) now wants member passed (fun h => ⟨fun _ _ x => (Option.some_ne_none _ (x.symm.trans (own1 h).1)).elim,(own1 h).2⟩) own2 taken owned next adds drain
#print axioms load_exact
end
end DrainStep

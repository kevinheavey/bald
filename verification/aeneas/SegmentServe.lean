import DropKept
import SegmentClaims

/-! A segment that `speculate` takes is a run of the model `Drain`. The model serves the entries one after the other. It queues a
reference to a member that comes later in the segment, which `speculate` leaves out, and drops it at the end (`Mores`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open LinkResolve (Object Demand Served Supplied Owners Provides Shelf Place Lazy demands)
namespace SegmentServe
open DrainRun AppendRows ClaimStep ClaimRows DrainStep SegmentClaims
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ProviderPick (number several)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M) (raise : Table → Member → Table → Prop)

/-- What is assumed about the inputs, whatever the drain does. `raises` says that `raise` puts the names of the member in the table,
with the flag set. The rows of a member name what the file defines and needs. -/
structure World (a : Archives) (us : List (List Shelf)) (place : Object → Place) : Prop where
  seated : Seated a us place
  base : Built a a.base
  /-- Bald may load any archive again. -/
  free : a.base.order.skip_backward = false
  distinct : Distinct a
  once : Once a
  plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false
  rows : ∀ (i : Std.Usize) o, a.member i.val = some o → ∃ row, members.call m i = ok (some row) ∧ (∀ t, Built a t → Names (σ := σ) a t row o) ∧
    ∀ rs : List Std.Usize, rs.map (·.val) = List.range (min row.1.val.length row.2.2.val.length) → Reads a row.1 row.2.1 row.2.2 rs (hard o)
  defs : ∀ (i : Std.Usize) o, a.member i.val = some o → ∀ k e (u : Std.Usize), a.entry k = some e → u.val = ProviderPick.label e → (Defines members m i u ↔ Provides k o)
  raises : ∀ t live (flags flags' : Slice Bool) (i : Std.Usize) o row later, At a t live flags → a.member i.val = some o → members.call m i = ok (some row) →
    raise t row later → flags'.val = flags.val.set i.val true → At a later (live ++ [o]) flags'

/-- The entry is for the demand, its member has the name, and `u` is the input that it comes from. -/
structure Ready (a : Archives) (start : List Object) (place : Object → Place) (u : Option Std.Usize) (s : Slot) : Prop extends Stands a start place s where
  gives : Provides s.demand.ref.key (chosen a s.user s.demand)
  origin : match u with | none => s.user ∈ start | some i => a.file i.val = some s.user

/-- The entries that a loaded member adds. -/
theorem new_ready (s : Seated a us place) (once : Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false) (plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false)
    {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o)
    {ds : List Demand} {qs : List Slot} (sub : ∀ d ∈ ds, d ∈ hard o) (run : Appended a t flags own i o ds qs) : ∀ q ∈ qs, Ready a start place (some i) q ∧ q.entry.after_provider = false := by
  have file := at_.sub _ _ here
  have flat : ∀ d ∈ ds, d.upgrade = false := fun d m => plain o ((s.members o).2 ⟨_,here⟩) d (List.mem_filter.1 (sub d m)).1
  intro q mem
  have st := (appended_exact (start := start) (reg := []) s once base free at_ here run flat).2 q mem
  clear sub flat
  induction run with
  | nil => cases mem
  | @cons d ds qs more one _ ih =>
    rcases List.mem_append.1 mem with mem | mem
    · unfold Appends at one
      cases e : a.entry d.ref.key with
      | none => rw [e] at one; subst one; cases mem
      | some n =>
        rw [e] at one
        obtain ⟨F,inst,hidden,b,_,_,rest⟩ := one
        cases b with
        | false => rw [ite_eq_right (by decide)] at rest; rw [rest.1] at mem; cases mem
        | true =>
          rw [ite_eq_left rfl] at rest
          obtain ⟨r,made,rfl⟩ := rest
          obtain ⟨m,p,pick,place_,offer,chose,_⟩ := at_.once s once e file
          obtain ⟨r',made',shape⟩ := MemberReference.queued flags false pick (at_.inside _ p place_) fun j _ => MemberReference.blocks_free (by rw [at_.order]; exact free) j i
          cases ok_inj (made'.symm.trans made)
          rcases shape with ⟨_,rfl⟩ | ⟨_,q',rfl,new⟩
          · cases mem
          · cases List.mem_singleton.1 mem
            refine ⟨⟨st,?_,file⟩,new.waits.2.1⟩
            change Provides d.ref.key (chosen a o d)
            rw [chose]
            exact offer
    · exact ih mem

/-- An entry that wants a member wants the one its slot names, and that member is not loaded. -/
theorem wanted_slot {t : Table} {live : List Object} {flags : Slice Bool} (at_ : At a t live flags) {q : Slot} (st : Stands a start place q) {i : Std.Usize}
    (want : q.entry.wanted t flags = ok (some i)) : a.member i.val = some (chosen a q.user q.demand) := by
  obtain ⟨m,hm,place_⟩ := st.provider
  obtain ⟨res,run,shape,_⟩ := DrainChoice.wanted_exact (at_.bytes _ q.entry st.entry) at_.plain st.plain st.kind (st.seen at_.toBuilt) hm flags (at_.inside _ _ place_)
  cases ok_inj (run.symm.trans want)
  obtain ⟨j,e,num⟩ := shape.resolve_left (by simp)
  cases e
  rw [num]; exact place_

/-- A late reference that the drain drops wants no member. -/
theorem dropped {t : Table} {flags : Slice Bool} {q : Entry} {k} (member : q.member = some k)
    (why_ : q.settled t = ok true ∨ q.settled t = ok false ∧ ∃ i : Std.Usize, q.target = ok i ∧ flags.val[i.val]? = some true) : q.wanted t flags = ok none := by
  unfold bald_resolve_extract_queue.QueueEntry.wanted
  rcases why_ with h | ⟨h,i,target,on⟩
  · exact (Straight.pass (show q.settled t = ok true from h) _).trans rfl
  · refine (Straight.pass (show q.settled t = ok false from h) _).trans ?_
    simp only [Bool.false_eq_true,ite_false]
    rw [member]
    refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue k) rfl _).trans ?_
    have index : k.index = ok i := by
      unfold bald_resolve_extract_queue.QueueEntry.target at target
      rw [member] at target
      replace target := bound target
      obtain ⟨_,e,target⟩ := target
      cases ok_inj e
      exact target
    have look : Slice.index_usize flags i = ok true := by
      unfold Slice.index_usize
      rw [show flags[i]? = some true from on]
    exact (Straight.pass index _).trans ((Straight.pass look _).trans rfl)

end
/-! ## The flags -/

theorem marked_keep {n : Nat} : ∀ {is : List Std.Usize} {v : List Bool}, v[n]? = some true → (is.foldl (fun l i => l.set i.val true) v)[n]? = some true := by
  intro is
  induction is with
  | nil => exact id
  | cons i is ih =>
    intro v h
    refine ih ?_
    have := (List.getElem?_eq_some_iff.1 h).1
    by_cases e : i.val = n
    · subst e; rw [List.getElem?_set_self this]
    · rw [List.getElem?_set_ne e]; exact h

theorem marked_length : ∀ {is : List Std.Usize} {v : List Bool}, (is.foldl (fun l i => l.set i.val true) v).length = v.length := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i is ih => intro v; rw [List.foldl_cons,ih,List.length_set]

theorem marked_mem {i : Std.Usize} : ∀ {is : List Std.Usize} {v : List Bool}, i ∈ is → i.val < v.length → (is.foldl (fun l i => l.set i.val true) v)[i.val]? = some true := by
  intro is
  induction is with
  | nil => intro _ h; cases h
  | cons j is ih =>
    intro v h lt
    by_cases mem : i ∈ is
    · exact ih mem (by simpa using lt)
    · have e : i = j := (List.mem_cons.1 h).resolve_right mem
      subst e
      rw [List.foldl_cons]
      exact marked_keep (show (v.set i.val true)[i.val]? = some true from List.getElem?_set_self lt)

theorem marked_other {n : Nat} : ∀ {is : List Std.Usize} {v : List Bool}, (∀ i ∈ is, i.val ≠ n) → (is.foldl (fun l i => l.set i.val true) v)[n]? = v[n]? := by
  intro is
  induction is with
  | nil => intro _ _; rfl
  | cons j is ih =>
    intro v h
    rw [List.foldl_cons,ih fun i m => h i (by simp [m]),List.getElem?_set_ne (h j (by simp))]

/-! ## One reference -/

theorem target_exact {q : Entry} {k} {i : Std.Usize} (member : q.member = some k) (target : q.target = ok i) : i.val = number k := by
  unfold bald_resolve_extract_queue.QueueEntry.target at target
  rw [member] at target
  replace target := bound target
  obtain ⟨_,e,target⟩ := target
  cases ok_inj e
  obtain ⟨j,index,ej⟩ := ProviderPick.index_exact k
  cases ok_inj (index.symm.trans target)
  exact ej

/-- An unsettled reference to a member that is not loaded wants it. -/
theorem open_wants {t : Table} {flags : Slice Bool} {q : Entry} {k} {i : Std.Usize} (member : q.member = some k) (settled : q.settled t = ok false)
    (target : q.target = ok i) (off : flags.val[i.val]? = some false) : q.wanted t flags = ok (some i) := by
  unfold bald_resolve_extract_queue.QueueEntry.wanted
  refine (Straight.pass settled _).trans ?_
  simp only [Bool.false_eq_true,ite_false]
  rw [member]
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue k) rfl _).trans ?_
  have index : k.index = ok i := by
    unfold bald_resolve_extract_queue.QueueEntry.target at target
    rw [member] at target
    replace target := bound target
    obtain ⟨_,e,target⟩ := target
    cases ok_inj e
    exact target
  have look : Slice.index_usize flags i = ok false := by
    unfold Slice.index_usize
    rw [show flags[i]? = some false from off]
  exact (Straight.pass index _).trans ((Straight.pass look _).trans rfl)

theorem flag_none {t : Table} {live : List Object} {flags : Slice Bool} (at_ : At a t live flags) {s : Slot} (st : Stands a start place s) {k}
    (member : s.entry.member = some k) (on : flags.val[number k]? = some true) : s.entry.wanted t flags = ok none := by
  obtain ⟨m,hm,place_⟩ := st.provider
  cases Option.some.inj (member.symm.trans hm)
  obtain ⟨res,run,_,why⟩ := DrainChoice.wanted_exact (at_.bytes _ s.entry st.entry) at_.plain st.plain st.kind (st.seen at_.toBuilt) member flags (at_.inside _ _ place_)
  rw [run,why.2 (.inr on)]

theorem flag_some {t : Table} {live : List Object} {flags : Slice Bool} (at_ : At a t live flags) {s : Slot} (st : Stands a start place s) {k} {i : Std.Usize}
    (member : s.entry.member = some k) (num : i.val = number k) (early : s.entry.after_provider = false) (off : flags.val[number k]? = some false) :
    s.entry.wanted t flags = ok (some i) := by
  obtain ⟨m,hm,place_⟩ := st.provider
  cases Option.some.inj (member.symm.trans hm)
  obtain ⟨res,run,shape,why⟩ := DrainChoice.wanted_exact (at_.bytes _ s.entry st.entry) at_.plain st.plain st.kind (st.seen at_.toBuilt) member flags (at_.inside _ _ place_)
  rcases shape with none_ | ⟨j,e,nj⟩
  · rcases why.1 none_ with (h | ⟨h | h,_⟩) | h
    · rw [st.waits.1] at h; cases h
    · rw [early] at h; cases h
    · rw [st.waits.2] at h; cases h
    · rw [off] at h; cases h
  · rw [run,e]
    exact congrArg (ok ∘ some) ((UScalar.eq_equiv _ _).2 (nj.trans num.symm))

/-- What wants nothing at the start of the segment wants nothing later. -/
theorem stays_none {t t' : Table} {live live' : List Object} {flags flags' : Slice Bool} (at_ : At a t live flags) (at' : At a t' live' flags') {s : Slot}
    (st : Stands a start place s) (early : s.entry.after_provider = false) (more : ∀ n : Nat, flags.val[n]? = some true → flags'.val[n]? = some true)
    (gone : s.entry.wanted t flags = ok none) : s.entry.wanted t' flags' = ok none := by
  obtain ⟨m,hm,place_⟩ := st.provider
  obtain ⟨res,run,shape,why⟩ := DrainChoice.wanted_exact (at_.bytes _ s.entry st.entry) at_.plain st.plain st.kind (st.seen at_.toBuilt) hm flags (at_.inside _ _ place_)
  cases ok_inj (run.symm.trans gone)
  rcases why.1 rfl with (h | ⟨h | h,_⟩) | h
  · rw [st.waits.1] at h; cases h
  · rw [early] at h; cases h
  · rw [st.waits.2] at h; cases h
  · exact flag_none at' st hm (more _ h)

/-! ## What a loaded member adds -/

/-- `from_member`, with the provider that `pick` chooses. -/
theorem from_exact {t : Table} {e : Name} {r : Std.Usize} {n : MemberReference.Member} (live : Slice Bool)
    (hidden : Bool) (pick : t.pick e r = ok n) (inside : number n < live.val.length) (free : t.order.skip_backward = false) :
    bald_resolve_extract_queue.QueueEntry.from_member t e r live hidden =
      ok (if live.val[number n]? = some true then none else some ⟨e,some n,n,false,false,false,hidden,false,false,false,false⟩) := by
  obtain ⟨i,r1,ei⟩ := ProviderPick.index_exact n
  obtain ⟨b,r2,eb⟩ := Straight.result (Slice.index_usize_spec live i (by rw [ei]; exact inside))
  have here : live.val[number n]? = some b := by rw [← ei,eb]; exact List.getElem?_eq_getElem _
  rw [here]
  cases b with
  | true => exact (Straight.pass pick _).trans ((Straight.pass r1 _).trans (Straight.pass r2 _))
  | false =>
    have open_ : t.order.blocks i r = ok false := by
      unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.blocks
      simp only [free,Bool.false_eq_true,ite_false]
    refine (Straight.pass pick _).trans ((Straight.pass r1 _).trans ((Straight.pass r2 _).trans ?_))
    refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass open_ _).trans ?_)
    exact Straight.pass (x := (⟨e,some n,n,false,false,false,false,false,false,false,false⟩ : Entry)) rfl _

/-- The provider of the reference is loaded at the end of the segment. -/
def Reached (flags : Slice Bool) (s : Slot) : Prop := ∃ k, s.entry.member = some k ∧ flags.val[number k]? = some true

open Classical in
/-- One demand of a member. `found` is what `speculate` reads with the table `t` of the start and the flags of the end. The serial drain
reads it with the table and the flags of the moment, when the segment has loaded `done`. -/
theorem one_more (s : Seated a us place) (free : a.base.order.skip_backward = false) {t now_ : Table} {live done : List Object} {flags flags' last : Slice Bool} (at0 : At a t live flags)
    (at_ : At a now_ (live ++ done) flags') (same : last.val.length = flags'.val.length) (more : ∀ n : Nat, flags'.val[n]? = some true → last.val[n]? = some true)
    {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {d : Demand} (plain : d.upgrade = false) {own : Owners}
    (quiet : Served (live ++ done) d → Quiet a now_ own i o d) {found : List Slot} (find : Appends a t last (fun _ => none) i o d found) :
    ∃ adds, Appends a now_ flags' own i o d adds ∧
      adds.filter (fun s => ¬Reached last s) = found.filter (fun s => ¬Supplied done s.demand.ref.key) := by
  have file := at_.sub _ _ here
  unfold Appends at find ⊢
  cases e : a.entry d.ref.key with
  | none =>
    rw [e] at find
    subst find
    exact ⟨[],rfl,rfl⟩
  | some n =>
    rw [e] at find
    obtain ⟨F,inst,hidden,b,own0,test,rest⟩ := find
    have own1 : SeedNeeds.Unshared now_ n ∨ inst.call_once hidden () = ok false := own0.imp_left fun h => (at_.shared _ _ e).mp ((at0.shared _ _ e).mpr h)
    let q : Entry := ⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
    obtain ⟨b0,test0,why0⟩ := DrainChoice.unmet_exact inst hidden (at0.bytes _ q e) plain own0
    cases ok_inj (test0.symm.trans test)
    obtain ⟨b1,test1,why1⟩ := DrainChoice.unmet_exact inst hidden (at_.bytes _ q e) plain own1
    obtain ⟨k,p,pick,place_,_,_⟩ := at_.pick s e file
    have pick0 : t.pick n i = ok k := by rw [at0.steady _ _ _ _ e file,← at_.steady _ _ _ _ e file]; exact pick
    cases b1 with
    | false =>
      have served : Served (live ++ done) d := by by_contra h; cases why1.2 h
      refine ⟨[],⟨F,inst,hidden,false,own1,test1,?_⟩,?_⟩
      · rw [ite_eq_right (by decide)]
        exact ⟨rfl,fun many m c own_ => quiet served n e many m c own_⟩
      · cases b with
        | false => rw [ite_eq_right (by decide)] at rest; rw [rest.1]; rfl
        | true =>
          rw [ite_eq_left rfl] at rest
          obtain ⟨r,_,rfl⟩ := rest
          have not_ := why0.1 rfl
          obtain ⟨o',mem,x,hx,ans⟩ := served
          have : o' ∈ done := (List.mem_append.1 mem).resolve_left fun h => not_ ⟨o',h,x,hx,ans⟩
          have sup : Supplied done d.ref.key := ⟨o',this,x,hx,ans.1⟩
          cases r <;> simp [sup]
    | true =>
      have not1 := why1.1 rfl
      have not0 : ¬Served live d := fun ⟨o',m,x⟩ => not1 ⟨o',List.mem_append_left _ m,x⟩
      cases why0.2 not0
      rw [ite_eq_left rfl] at rest
      obtain ⟨r,made,rfl⟩ := rest
      rw [from_exact last false pick0 (by rw [same]; exact at_.inside _ p place_) (by rw [at0.order]; exact free)] at made
      cases ok_inj made
      have unsup : ¬Supplied done d.ref.key := fun ⟨o',m,x,hx,ex⟩ => not1 ⟨o',List.mem_append_right _ m,x,hx,ex,.inl plain⟩
      refine ⟨(if flags'.val[number k]? = some true then none else some (⟨n,some k,k,false,false,false,false,false,false,false,false⟩ : Entry)).toList.map (⟨o,d,·⟩),
        ⟨F,inst,hidden,true,own1,test1,?_⟩,?_⟩
      · exact (ite_eq_left rfl).mpr ⟨_,from_exact flags' false pick (at_.inside _ p place_) (by rw [at_.order]; exact free),rfl⟩
      · by_cases on : flags'.val[number k]? = some true
        · rw [ite_eq_left on,ite_eq_left (more _ on)]; rfl
        · rw [ite_eq_right on]
          by_cases on' : last.val[number k]? = some true
          · rw [ite_eq_left on']; simp [Reached,on']
          · rw [ite_eq_right on']; simp [Reached,on',unsup]

open Classical in
theorem all_more (s : Seated a us place) (free : a.base.order.skip_backward = false) {t now_ : Table} {live done : List Object} {flags flags' last : Slice Bool} (at0 : At a t live flags)
    (at_ : At a now_ (live ++ done) flags') (same : last.val.length = flags'.val.length) (more : ∀ n : Nat, flags'.val[n]? = some true → last.val[n]? = some true)
    {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {own : Owners} {ds : List Demand} {found : List Slot}
    (find : Appended a t last (fun _ => none) i o ds found) : (∀ d ∈ ds, d.upgrade = false) → (∀ d ∈ ds, Served (live ++ done) d → Quiet a now_ own i o d) →
    ∃ adds, Appended a now_ flags' own i o ds adds ∧
      adds.filter (fun s => ¬Reached last s) = found.filter (fun s => ¬Supplied done s.demand.ref.key) := by
  induction find with
  | nil => exact fun _ _ => ⟨[],.nil,rfl⟩
  | cons one _ ih =>
    intro plain quiet
    obtain ⟨x,hx,ex⟩ := one_more s free at0 at_ same more here (plain _ (by simp)) (quiet _ (by simp)) one
    obtain ⟨y,hy,ey⟩ := ih (fun d m => plain d (by simp [m])) fun d m => quiet d (by simp [m])
    exact ⟨x ++ y,.cons hx hy,by rw [List.filter_append,List.filter_append,ex,ey]⟩

open Classical in
/-- What the serial drain adds for each member of the segment (`adds`), beside what `speculate` found. -/
inductive Mores (a : Archives) (start : List Object) (place : Object → Place) (last : Slice Bool) :
    List Object → List (Std.Usize × Std.Usize) → List (List Slot) → List (List Slot) → Prop
  | nil {done} : Mores a start place last done [] [] []
  | cons {done i o out found founds adds addss} : a.member i.2.val = some o → (∀ s ∈ adds, Ready a start place (some i.2) s ∧ s.entry.after_provider = false) →
      adds.filter (fun s => ¬Reached last s) = found.filter (fun s => ¬Supplied (done ++ [o]) s.demand.ref.key) →
      Mores a start place last (done ++ [o]) out founds addss → Mores a start place last done (i :: out) (found :: founds) (adds :: addss)

/-! ## The claims -/

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M) (raise : Table → Member → Table → Prop)

/-- A conflict stays on record. -/
theorem claiming_stays {t : Table} {seg : List Entry} (flat : ∀ q ∈ seg, q.upgrade_common = false) {ps taken out} {c c' : Chosen (σ := σ)}
    (run : Claiming members m t seg ps taken c out c') : c.contested.1 = true → c'.contested.1 = true := by
  have admits_ {q : Entry} {c d : Chosen (σ := σ)} {i b} (mem : q ∈ seg) (h : Chosen.admits c t q i = ok (b,d)) (x : c.contested.1 = true) : d.contested.1 = true := by
    obtain ⟨multi,_,what⟩ := admits_exact (flat _ mem) h
    cases multi with
    | false => simp only [Bool.false_eq_true,ite_false] at what; rw [what.2.1]; exact x
    | true =>
      simp only [ite_true] at what
      obtain ⟨_,_,_,_,_,what⟩ := what
      split at what
      · rw [what.2.1]; exact x
      · obtain ⟨_,_,r,_⟩ := what; rw [r,x]; rfl
  induction run with
  | nil => exact fun x => x
  | again _ _ ih => exact ih
  | refuse _ at_ ad _ ih => exact fun x => ih (admits_ (List.mem_of_getElem? at_) ad x)
  | claim _ at_ ad _ re note _ _ stays _ ih =>
    exact fun x => ih (stays (by rw [(noted_same note).2,re.1]; exact admits_ (List.mem_of_getElem? at_) ad x))

/-- **The references of a segment, one after the other, in the model.** `t`, `live` and `flags` are the state at the start, `done` what the
segment has loaded so far. -/
theorem serve_exact (w : World (σ := σ) members m raise a us place) {t : Table} {live : List Object} {flags last : Slice Bool} (at0 : At a t live flags)
    {seg : List Entry} {cE : Chosen (σ := σ)} (silent : cE.contested.1 = false) :
    ∀ {rem : List Slot} {n : Nat} {picks taken} {c : Chosen (σ := σ)} {out now_ flags' done founds end_}, Picks t flags n (rem.map Slot.entry) picks →
      Claiming members m t seg picks taken c out cE → (∀ q ∈ seg, q.upgrade_common = false) → (∀ j : Nat, seg[n+j]? = (rem.map Slot.entry)[j]?) →
      (∀ s ∈ rem, Stands a start place s ∧ Provides s.demand.ref.key (chosen a s.user s.demand)) →
      (∀ (j : Nat) s, rem[j]? = some s → s.entry.after_provider = true → n + j = 0) → (n = 0 → now_ = t ∧ flags' = flags ∧ done = []) →
      (n = 0 → ∀ s, rem[0]? = some s → s.entry.wanted t flags = ok none → s.entry.after_provider = true → s.entry.in_group = true → chosen a s.user s.demand ∈ live) →
      At a now_ (live ++ done) flags' → flags'.val = taken.foldl (fun l i => l.set i.val true) flags.val →
      List.Forall₂ (fun i o => a.member i.val = some o) taken done → Known a (live ++ done) c →
      Raised members m raise now_ (out.map Prod.snd) end_ → last.val = (out.map Prod.snd).foldl (fun l i => l.set i.val true) flags'.val →
      (∀ (j : Nat) s (off i : Std.Usize) o, rem[j]? = some s → (off,i) ∈ out → off.val = n + j → a.member i.val = some o → s.user ∈ start ∨ ¬Back a o s.user) →
      List.Forall₂ (fun x f => ∃ o, a.member x.2.val = some o ∧ Appended a t last (fun _ => none) x.2 o (hard o) f) out founds →
      (∀ pre (x : Std.Usize × Std.Usize) post o, out = pre ++ x :: post → a.member x.2.val = some o → ∀ d ∈ hard o,
        Served live d ∨ (∃ i ∈ taken ++ (pre ++ [x]).map Prod.snd, ∃ p, a.member i.val = some p ∧ Provides d.ref.key p) → Quiet a t (ownOf a cE) x.2 o d) →
      ∃ all addss, At a end_ (live ++ all) last ∧ Known a (live ++ all) cE ∧ Mores a start place last done out founds addss ∧
        (∀ k p x, ownOf a c k = some (p,x) → ∃ y, ownOf a cE k = some (p,y)) ∧ ∀ others result,
          Drain a start (live ++ all) (others ++ addss.flatten) (ownOf a cE) result → Drain a start (live ++ done) (rem ++ others) (ownOf a c) result := by
  intro rem
  induction rem with
  | nil =>
    intro n picks taken c out now_ flags' done founds end_ picked claims _ _ _ _ _ _ at_ _ _ known raised marks _ finds _
    cases picked
    cases claims
    cases raised
    cases finds
    have same : last = flags' := (Slice.eq_iff _ _).2 marks
    subst same
    exact ⟨done,[],at_,known,.nil,fun _ _ x h => ⟨x,h⟩,fun others result h => by simpa using h⟩
  | cons s rem ih =>
    intro n picks taken c out now_ flags' done founds end_ picked claims flat looks good early zero shared at_ sofar objs known raised marks passed finds quiet
    have looks' : ∀ j : Nat, seg[n+1+j]? = (rem.map Slot.entry)[j]? := fun j => by
      have := looks (j+1)
      rw [show n+(j+1) = n+1+j by omega] at this
      simpa using this
    have early' : ∀ (j : Nat) s', rem[j]? = some s' → s'.entry.after_provider = true → n + 1 + j = 0 := fun j s' h x => by
      have := early (j+1) s' (by simpa using h) x
      omega
    have passed' : ∀ {out' : List (Std.Usize × Std.Usize)}, (∀ y ∈ out', y ∈ out) → ∀ (j : Nat) s' (off i : Std.Usize) o, rem[j]? = some s' → (off,i) ∈ out' → off.val = n + 1 + j → a.member i.val = some o →
        s'.user ∈ start ∨ ¬Back a o s'.user := fun sub j s' off i o h mem e => passed (j+1) s' off i o (by simpa using h) (sub _ mem) (by omega)
    obtain ⟨stands,gives⟩ := good s (by simp)
    have here : seg[n]? = some s.entry := by simpa using looks 0
    have grown : ∀ k : Nat, flags.val[k]? = some true → flags'.val[k]? = some true := fun k h => by rw [sofar]; exact marked_keep h
    have late : s.entry.after_provider = true → n = 0 := fun h => by simpa using early 0 s (by simp) h
    -- What is dropped without a look at the claims.
    have drop {rest result} (gone : s.entry.wanted now_ flags' = ok none) (atstart : n = 0 → s.entry.wanted t flags = ok none)
        (h : Drain a start (live ++ done) rest (ownOf a c) result) : Drain a start (live ++ done) (s :: rest) (ownOf a c) result :=
      .drop at_ gone (fun x g => List.mem_append_left _ (shared (late x) s (by simp) (atstart (late x)) x g)) h
    obtain ⟨k,member,placed⟩ := stands.provider
    cases picked with
    | skip why_ picked =>
      have gone0 := dropped (flags := flags) member why_
      have gone : s.entry.wanted now_ flags' = ok none := by
        cases x : s.entry.after_provider with
        | true =>
          obtain ⟨rfl,rfl,_⟩ := zero (late x)
          exact gone0
        | false => exact stays_none at0 at_ stands x grown gone0
      obtain ⟨all,addss,r1,r2,r3,r4,r5⟩ := ih picked claims flat looks' (fun s' h => good s' (by simp [h])) early' (by omega) (by omega) at_ sofar objs known raised marks
        (passed' fun _ h => h) finds quiet
      exact ⟨all,addss,r1,r2,r3,r4,fun others result h => drop gone (fun _ => gone0) (r5 _ _ h)⟩
    | @pick _ _ _ ps off i eoff settled target off_ picked =>
      have num := target_exact member target
      have wants0 := open_wants member settled target off_
      cases claims with
      | again mem claims =>
        have on : flags'.val[number k]? = some true := by
          rw [← num,sofar]
          exact marked_mem mem (List.getElem?_eq_some_iff.1 off_).1
        obtain ⟨all,addss,r1,r2,r3,r4,r5⟩ := ih picked claims flat looks' (fun s' h => good s' (by simp [h])) early' (by omega) (by omega) at_ sofar objs known raised marks
          (passed' fun _ h => h) finds quiet
        refine ⟨all,addss,r1,r2,r3,r4,fun others result h => drop (flag_none at_ stands member on) (fun z => ?_) (r5 _ _ h)⟩
        obtain ⟨rfl,rfl,rfl⟩ := zero z
        cases objs
        cases mem
      | @refuse _ _ _ admitted _ _ q _ _ fresh at' admits claims =>
        have q_ : q = s.entry := Option.some.inj (at'.symm.trans (by rw [eoff]; exact here))
        subst q_
        have off' : flags'.val[number k]? = some false := by
          rw [← num,sofar,marked_other (fun j mj e => fresh ((UScalar.eq_equiv j i).2 e ▸ mj))]; exact off_
        have wants : s.entry.wanted now_ flags' = ok (some i) := by
          cases x : s.entry.after_provider with
          | true =>
            obtain ⟨rfl,rfl,_⟩ := zero (late x)
            exact wants0
          | false => exact flag_some at_ stands member num x off'
        have quiet_ : admitted.contested.1 = false := by
          cases x : admitted.contested.1 with
          | false => rfl
          | true => exact absurd (claiming_stays members m flat claims x) (by rw [silent]; simp)
        have obj : a.member i.val = some (chosen a s.user s.demand) := by rw [num]; exact placed
        have same : ∀ n, got admitted n = got c n ∨ got c n = none ∧ False ∨ got admitted n = got c n := by
          intro v
          obtain ⟨multi,_,what⟩ := admits_exact stands.kind admits
          cases multi with
          | false => simp at what
          | true =>
            simp only [ite_true] at what
            obtain ⟨u,_,j,cl,there,what⟩ := what
            split at what
            · simp at what
            · rename_i other
              obtain ⟨_,_,_,_,all⟩ := what
              rw [all]
              split
              · rename_i e; subst e
                simp only [Bool.false_eq_true,ite_false]
                cases g : got c v with
                | none => rw [g] at there; cases there; exact (other rfl).elim
                | some y => rw [g] at there; exact .inl (congrArg some there.symm)
              · exact .inl rfl
        have same : ∀ n, got admitted n = got c n := fun n => by rcases same n with h | ⟨_,h⟩ | h <;> first | exact h | exact h.elim
        have known' : Known a (live ++ done) admitted := fun k e v j cl he many hv g => known k e v j cl he many hv ((same v).symm.trans g)
        obtain ⟨all,addss,r1,r2,r3,r4,r5⟩ := ih picked claims flat looks' (fun s' h => good s' (by simp [h])) early' (by omega) (by omega) at_ sofar objs known' raised marks
          (passed' fun _ h => h) finds quiet
        refine ⟨all,addss,r1,r2,r3,?_,fun others result h => refuse_exact w.seated at_ at0.order known stands.entry stands.kind wants obj admits quiet_ (r5 _ _ h)⟩
        rw [own_same same] at r4
        exact r4
      | @claim _ _ _ admitted noted before claimed out' _ q kind ks _ _ fresh at' admits p1 r1 note named done_ stays claims =>
        have q_ : q = s.entry := Option.some.inj (at'.symm.trans (by rw [eoff]; exact here))
        subst q_
        have off' : flags'.val[number k]? = some false := by
          rw [← num,sofar,marked_other (fun j mj e => fresh ((UScalar.eq_equiv j i).2 e ▸ mj))]; exact off_
        have wants : s.entry.wanted now_ flags' = ok (some i) := by
          cases x : s.entry.after_provider with
          | true =>
            obtain ⟨rfl,rfl,_⟩ := zero (late x)
            exact wants0
          | false => exact flag_some at_ stands member num x off'
        have obj : a.member i.val = some (chosen a s.user s.demand) := by rw [num]; exact placed
        have quiet_ : claimed.contested.1 = false := by
          cases x : claimed.contested.1 with
          | false => rfl
          | true => exact absurd (claiming_stays members m flat claims x) (by rw [silent]; simp)
        obtain ⟨row,symbols,defs,_⟩ := w.rows _ _ obj
        obtain ⟨o_,call,rows⟩ := named
        cases ok_inj (call.symm.trans symbols)
        obtain ⟨rs,rows_,keys_⟩ := rows
        have unloaded : chosen a s.user s.demand ∉ live ++ done := fun l => by
          have := (at_.flag _ _ obj).2 l
          rw [num,off'] at this; cases this
        obtain ⟨p2,r2⟩ := noted_same note
        obtain ⟨known',own1,own2,taken',owned⟩ := owns_exact (after := claimed) w.seated w.base w.distinct (leads_exact at0.toBuilt) at0.order unloaded known stands.entry stands.kind obj gives admits
          (p2.trans p1) (r2.trans r1.1) (defs t at0.toBuilt rs ks rows_ keys_) done_ stays quiet_ fun _ => rfl
        cases raised with
        | without none_ _ => rw [symbols] at none_; cases ok_inj none_
        | @row _ next _ _ _ row' some_ up raised =>
        cases Option.some.inj (ok_inj (symbols.symm.trans some_))
        let flags1 : Slice Bool := .from (flags'.val.set i.val true) (by rw [List.length_set]; exact flags'.property)
        have flags1_ : flags1.val = flags'.val.set i.val true := Slice.from_val _ _
        have at1 : At a next (live ++ (done ++ [chosen a s.user s.demand])) flags1 := by
          rw [← List.append_assoc]
          exact w.raises _ _ _ _ _ _ _ _ at_ obj symbols up flags1_
        rw [List.append_assoc] at known'
        have marks' : last.val = (out'.map Prod.snd).foldl (fun l i => l.set i.val true) flags1.val := by rw [marks,flags1_]; rfl
        have sofar' : flags1.val = (taken ++ [i]).foldl (fun l i => l.set i.val true) flags.val := by rw [List.foldl_append,← sofar,flags1_]; rfl
        have objs' : List.Forall₂ (fun (i : Std.Usize) o => a.member i.val = some o) (taken ++ [i]) (done ++ [chosen a s.user s.demand]) := List.rel_append objs (.cons obj .nil)
        cases finds with
        | @cons _ found _ founds' one finds =>
        obtain ⟨o1,ho1,find⟩ := one
        cases Option.some.inj (ho1.symm.trans obj)
        obtain ⟨all,addss,g1,g2,g3,g4,g5⟩ := ih (now_ := next) (flags' := flags1) picked claims flat looks' (fun s' h => good s' (by simp [h])) early' (by omega) (by omega) at1 sofar' objs' known' raised marks'
          (passed' fun _ h => by simp [h]) finds (by
            intro pre x post o e ho d md h
            refine quiet ((off,i) :: pre) x post o (by rw [e]; rfl) ho d md (h.imp id ?_)
            rintro ⟨j,mj,h⟩
            exact ⟨j,by simpa [or_assoc] using mj,h⟩)
        -- What the serial drain adds for this member.
        have keepsOwner : ∀ k p x, ownOf a c k = some (p,x) → ∃ y, ownOf a claimed k = some (p,y) := by
          intro k' p x h
          have : ownOf a admitted k' = some (p,x) := by
            by_cases e : k' = s.demand.ref.key
            · subst e
              by_cases sev : Several a s.demand.ref.key
              · rw [(own1 sev).1] at h; cases h
              · rw [own2 _ (.inr sev)]; exact h
            · rw [own2 _ (.inl e)]; exact h
          rcases taken' k' with e | ⟨e,_⟩
          · exact ⟨x,by rw [e]; exact this⟩
          · rw [this] at e; cases e
        obtain ⟨adds,app,both⟩ := all_more (own := ownOf a claimed) w.seated w.free at0 at1 (by rw [marks',marked_length]) (fun n h => by rw [marks']; exact marked_keep h) obj find
          (fun d md => w.plain _ ((w.seated.members _).2 ⟨_,obj⟩) d (List.mem_filter.1 md).1) (by
            intro d md served e he many p x own_
            obtain ⟨y,own_⟩ := g4 _ _ _ own_
            have := quiet [] (off,i) out' _ rfl obj d md (by
              obtain ⟨o',mem,z,hz,ans⟩ := served
              rcases List.mem_append.1 mem with mem | mem
              · exact .inl ⟨o',mem,z,hz,ans⟩
              · refine .inr ?_
                obtain ⟨j,mj,hj⟩ : ∃ j ∈ taken ++ [i], a.member j.val = some o' := by
                  clear * - objs' mem
                  generalize taken ++ [i] = ts at objs'
                  generalize done ++ [chosen a s.user s.demand] = os at objs' mem
                  induction objs' with
                  | nil => cases mem
                  | cons h _ ih =>
                    rcases List.mem_cons.1 mem with rfl | mem
                    · exact ⟨_,by simp,h⟩
                    · obtain ⟨j,mj,hj⟩ := ih mem; exact ⟨j,by simp [mj],hj⟩
                exact ⟨j,by simpa using mj,o',hj,z,hz,ans.1⟩) e he many p y own_
            rcases this with ⟨n',pn,hn⟩ | back
            · exact .inl ⟨n',by rw [at1.steady _ _ _ _ he (at1.sub _ _ obj),← at0.steady _ _ _ _ he (at1.sub _ _ obj)]; exact pn,hn⟩
            · exact .inr back)
        have ready := new_ready (start := start) w.seated w.once w.base w.free w.plain at1 obj (fun _ h => h) app
        refine ⟨all,adds :: addss,g1,g2,.cons obj ready both g3,fun k' p x h => ?_,fun others result h => ?_⟩
        · obtain ⟨y,h⟩ := keepsOwner _ _ _ h
          exact g4 _ _ _ h
        · have next_ := g5 (others ++ adds) result (by simpa [List.append_assoc] using h)
          rw [← List.append_assoc] at next_
          have at1' := at1
          rw [← List.append_assoc] at at1' next_
          have pass := passed 0 s off i _ (by simp) (by simp) (by omega) obj
          refine .load (mid := ownOf a admitted) at_ wants obj pass (fun h => ⟨fun _ _ x => (Option.some_ne_none _ (x.symm.trans (own1 h).1)).elim,(own1 h).2⟩) own2 taken' owned at1' app ?_
          simpa [List.append_assoc] using next_
#print axioms serve_exact
end

open Classical in
/-- Entries whose member is loaded can be dropped, wherever they are in the queue. -/
theorem thin {t : Table} {live : List Object} {last : Slice Bool} (at_ : At a t live last) {own result} :
    ∀ {l : List Slot} {x : List Slot}, (∀ s ∈ l, Stands a start place s ∧ s.entry.after_provider = false) →
      Drain a start live (x ++ l.filter fun s => ¬Reached last s) own result → Drain a start live (x ++ l) own result := by
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons s l ih =>
    intro x good h
    obtain ⟨stands,early⟩ := good s (by simp)
    by_cases r : Reached last s
    · rw [List.filter_cons_of_neg (by simpa using r)] at h
      obtain ⟨k,member,on⟩ := r
      have rest := ih (fun s' m => good s' (by simp [m])) h
      exact .order List.perm_middle (.drop at_ (flag_none at_ stands member on) (fun x => by rw [early] at x; cases x) rest)
    · rw [List.filter_cons_of_pos (by simpa using r)] at h
      have := ih (x := x ++ [s]) (fun s' m => good s' (by simp [m])) (by simpa using h)
      simpa using this

/-- What the references found are for. -/
theorem found_slot (s : Seated a us place) (free : a.base.order.skip_backward = false) {t : Table} {live : List Object} {flags last : Slice Bool} (at0 : At a t live flags) (same : last.val.length = flags.val.length)
    {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds : List Demand} {found : List Slot} (find : Appended a t last (fun _ => none) i o ds found) :
    ∀ x ∈ found, a.entry x.demand.ref.key = some x.entry.entry ∧ x.demand ∈ ds ∧ x.entry.upgrade_common = false ∧ x.entry.local = false := by
  induction find with
  | nil => intro x h; cases h
  | @cons d ds qs more one _ ih =>
    intro x h
    rcases List.mem_append.1 h with h | h
    · unfold Appends at one
      cases e : a.entry d.ref.key with
      | none => rw [e] at one; subst one; cases h
      | some n =>
        rw [e] at one
        obtain ⟨F,inst,hidden,b,_,_,rest⟩ := one
        cases b with
        | false => rw [ite_eq_right (by decide)] at rest; rw [rest.1] at h; cases h
        | true =>
          rw [ite_eq_left rfl] at rest
          obtain ⟨r,made,rfl⟩ := rest
          obtain ⟨k,p,pick,place_,_,_⟩ := at0.pick s e (at0.sub _ _ here)
          rw [from_exact last false pick (by rw [same]; exact at0.inside _ p place_) (by rw [at0.order]; exact free)] at made
          cases ok_inj made
          split at h
          · cases h
          · cases List.mem_singleton.1 h
            exact ⟨e,by simp,rfl,rfl⟩
    · obtain ⟨h1,h2,h3⟩ := ih x h
      exact ⟨h1,by simp [h2],h3⟩

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M) (raise : Table → Member → Table → Prop)

/-- A name that a loaded file defines has a definition in the table. -/
theorem served_state {t : Table} {q : Entry} {live : List Object} {d : Demand} (records : SeedNeeds.Records t q live d.ref.key) (ordinary : d.upgrade = false) (kind : q.upgrade_common = false) (visible : q.local = false)
    (sup : Supplied live d.ref.key) : q.definition_state t ≠ ok .None := by
  have both := (SeedNeeds.state_exact records).2
  have pos : 1 ≤ SeedNeeds.strongest live d.ref.key := by
    obtain ⟨o,mo,x,mx,key⟩ := sup
    have := (SeedNeeds.served_iff live d).1 ⟨o,mo,x,mx,key,.inl ordinary⟩
    rw [ordinary] at this
    simpa using this
  have small := SeedNeeds.strongest_le live d.ref.key
  have state_ : SeedNeeds.state (SeedNeeds.strongest live d.ref.key) ≠ .None := by
    have : SeedNeeds.strongest live d.ref.key = 1 ∨ SeedNeeds.strongest live d.ref.key = 2 ∨ SeedNeeds.strongest live d.ref.key = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp [SeedNeeds.state]
  obtain ⟨e,member,fallback,upgrade,after,group,local_,early,blocked,expression,late⟩ := q
  cases kind
  cases visible
  unfold bald_resolve_extract_queue.QueueEntry.definition_state
  simp only [Bool.false_eq_true,ite_false]
  intro h
  exact state_ (ok_inj (both.symm.trans h))

open Classical in
/-- `speculate` keeps what the serial drain adds, without the references to members that the segment loads. -/
theorem kept_exact (w : World (σ := σ) members m raise a us place) {t later : Table} {live all : List Object} {flags last : Slice Bool} (at0 : At a t live flags)
    (at_ : At a later (live ++ all) last) (same : last.val.length = flags.val.length) {every : List (List Entry)} :
    ∀ {done out founds addss}, Mores a start place last done out founds addss →
      List.Forall₂ (fun (x : Std.Usize × Std.Usize) f => ∃ o, a.member x.2.val = some o ∧ Appended a t last (fun _ => none) x.2 o (hard o) f) out founds →
      (∀ f ∈ founds, f.map Slot.entry ∈ every) → ∀ {taken : List Std.Usize}, List.Forall₂ (fun i o => a.member i.val = some o) taken done →
      (∀ o ∈ done, o ∈ live ++ all) → (∀ (x : Std.Usize × Std.Usize), x ∈ out → ∀ o, a.member x.2.val = some o → o ∈ live ++ all) →
      keep members m later every taken (out.map Prod.snd) (founds.map fun f => f.map Slot.entry) = addss.map fun l => (l.filter fun s => ¬Reached last s).map Slot.entry := by
  intro done out founds addss run
  induction run with
  | nil => intro _ _ taken _ _ _; cases taken <;> rfl
  | @cons done i o out found founds adds addss obj _ both _ ih =>
    intro finds inEvery taken objs loaded loads
    cases finds with | cons one finds =>
    obtain ⟨o1,ho1,find⟩ := one
    cases Option.some.inj (ho1.symm.trans obj)
    have objs' : List.Forall₂ (fun (i : Std.Usize) o => a.member i.val = some o) (taken ++ [i.2]) (done ++ [o]) := List.rel_append objs (.cons obj .nil)
    have loaded' : ∀ p ∈ done ++ [o], p ∈ live ++ all := by
      intro p h
      rcases List.mem_append.1 h with h | h
      · exact loaded p h
      · cases List.mem_singleton.1 h; exact loads i (by simp) o obj
    simp only [List.map_cons,keep]
    refine congrArg₂ _ ?_ (ih finds (fun f h => inEvery f (by simp [h])) objs' loaded' fun x h => loads x (by simp [h]))
    rw [both,List.filter_map]
    refine congrArg _ (List.filter_congr fun s hs => ?_)
    obtain ⟨entry,hard_,kind,visible⟩ := found_slot w.seated w.free at0 same obj find s hs
    obtain ⟨u,hu,label_⟩ := ProviderPick.key_exact s.entry.entry
    simp only [Function.comp_apply,decide_not,Bool.not_eq_eq_eq_not,Bool.not_not]
    refine decide_eq_decide.2 ⟨?_,?_⟩
    · rintro ⟨k,hk,_,j,mj,defines⟩
      cases ok_inj (hu.symm.trans hk)
      have : ∃ p ∈ done ++ [o], a.member j.val = some p := by
        clear * - objs' mj
        generalize taken ++ [i.2] = ts at objs' mj
        generalize done ++ [o] = os at objs'
        induction objs' with
        | nil => cases mj
        | cons h _ ih =>
          rcases List.mem_cons.1 mj with rfl | mj
          · exact ⟨_,by simp,h⟩
          · obtain ⟨p,mp,hp⟩ := ih mj; exact ⟨p,by simp [mp],hp⟩
      obtain ⟨p,mp,hp⟩ := this
      exact ⟨p,mp,(w.defs _ _ hp _ _ _ entry label_).1 defines⟩
    · rintro ⟨p,mp,provides⟩
      have : ∃ j ∈ taken ++ [i.2], a.member j.val = some p := by
        clear * - objs' mp
        generalize taken ++ [i.2] = ts at objs'
        generalize done ++ [o] = os at objs' mp
        induction objs' with
        | nil => cases mp
        | cons h _ ih =>
          rcases List.mem_cons.1 mp with rfl | mp
          · exact ⟨_,by simp,h⟩
          · obtain ⟨j,mj,hj⟩ := ih mp; exact ⟨j,by simp [mj],hj⟩
      obtain ⟨j,mj,hj⟩ := this
      refine ⟨u,hu,⟨_,inEvery found (by simp),_,List.mem_map_of_mem hs,hu,?_⟩,j,mj,(w.defs _ _ hj _ _ _ entry label_).2 provides⟩
      exact served_state (at_.bytes _ s.entry entry) (w.plain _ ((w.seated.members _).2 ⟨_,obj⟩) _ (List.mem_filter.1 hard_).1) kind visible ⟨p,loaded' p mp,provides⟩

/-- What is assumed of a segment. No reference that loads a member leads back to an archive that GNU ld has passed. A reference of a loaded
member to a name that is defined, at the start or by the segment up to that member, is quiet: otherwise the drain reports the name. -/
structure Segment (a : Archives) (t : Table) (u : List (Option Std.Usize)) (last : Chosen (σ := σ)) (claimed : List (Std.Usize × Std.Usize)) : Prop where
  onward : ∀ (off i j : Std.Usize) o p, (off,i) ∈ claimed → u[off.val]? = some (some j) → a.member i.val = some o → a.file j.val = some p → ¬Back a o p
  quiet : ∀ pre (x : Std.Usize × Std.Usize) post o, claimed = pre ++ x :: post → a.member x.2.val = some o → ∀ d ∈ hard o, ∀ e k, a.entry d.ref.key = some e → e.key = ok k →
    (∃ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) (hidden : F), bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok false) ∨
      (∃ i ∈ (pre ++ [x]).map Prod.snd, Defines members m i k) → Quiet a t (ownOf a last) x.2 o d

variable {R : Type} (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))) (rename : R) (why : Bool)

open Classical in
/-- **One call of `speculate` is a run of the model.** `slots` stand for the queue from `head` on, and `new` for what the call adds. -/
theorem batch_exact (w : World (σ := σ) members m raise a us place) {t later : Table} {live : List Object} {head head' : Std.Usize} {c c' : Chosen (σ := σ)}
    {queue queue' : alloc.vec.Vec Entry} {flags flags' : Slice Bool} {claimed added} (batch : Batch members names m rename why t later head c queue flags head' c' queue' flags' claimed added)
    (at0 : At a t live flags) (known : Known a live c) (silent : c'.contested.1 = false) (shadow : c'.group_shadows.entries = []) (raised : Raised members m raise t (claimed.map Prod.snd) later)
    {slots : List Slot} {u : List (Option Std.Usize)} (entries : slots.map Slot.entry = queue.val.drop head.val) (each : List.Forall₂ (Ready a start place) u slots)
    (early : ∀ s ∈ slots.tail, s.entry.after_provider = false)
    (shared : ∀ s, slots[0]? = some s → s.entry.wanted t flags = ok none → s.entry.after_provider = true → s.entry.in_group = true → chosen a s.user s.demand ∈ live)
    (calm : Segment members m a t u c' claimed) :
    ∃ live' new, At a later live' flags' ∧ Known a live' c' ∧ new.map Slot.entry = added.flatten ∧ (∀ s ∈ new, s.entry.after_provider = false) ∧
      List.Forall₂ (Ready a start place) (List.zipWith (fun (x : Std.Usize × Std.Usize) es => List.replicate es.length (some x.2)) claimed added).flatten new ∧ ∀ others result,
        Drain a start live' (slots.drop (head'.val - head.val) ++ others ++ new) (ownOf a c') result → Drain a start live (slots ++ others) (ownOf a c) result := by
  obtain ⟨onward,inside,⟨picks,last,picked,claims,same,reports,_⟩,marks,⟨found,finds,rfl⟩,_⟩ := batch
  have own_ : ownOf a c' = ownOf a last := own_same same
  have marks : flags'.val = (claimed.map Prod.snd).foldl (fun l i => l.set i.val true) flags.val := by rw [marks,List.foldl_map]
  have size : flags'.val.length = flags.val.length := by rw [marks,marked_length]
  have seg_ : (queue.val.take head'.val).drop head.val = (slots.take (head'.val - head.val)).map Slot.entry := by
    rw [List.map_take,entries,List.drop_take]
  rw [seg_] at picked claims
  have good : ∀ s ∈ slots, Stands a start place s ∧ Provides s.demand.ref.key (chosen a s.user s.demand) := by
    intro s h
    clear * - each h
    induction each with
    | nil => cases h
    | cons one _ ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨one.toStands,one.gives⟩
      · exact ih h
  have loads : ∀ x ∈ claimed, ∃ o, a.member x.2.val = some o := by
    have sub : ∀ {seg : List Entry} {n : Nat} {rem : List Slot} {picks : List (Std.Usize × Std.Usize)} {taken : List Std.Usize} {c c' : Chosen (σ := σ)} {out}, Picks t flags n (rem.map Slot.entry) picks → Claiming members m t seg picks taken c out c' →
        (∀ s ∈ rem, Stands a start place s ∧ Provides s.demand.ref.key (chosen a s.user s.demand)) → ∀ x ∈ out, ∃ o, a.member x.2.val = some o := by
      intro seg n rem
      induction rem generalizing n with
      | nil => intro _ _ _ _ _ p q _ x h; cases p; cases q; cases h
      | cons s rem ih =>
        intro _ _ _ _ _ p q good x h
        have rest := fun s' (h : s' ∈ rem) => good s' (by simp [h])
        cases p with
        | skip _ p => exact ih p q rest x h
        | pick _ _ target _ p =>
          cases q with
          | again _ q => exact ih p q rest x h
          | refuse _ _ _ q => exact ih p q rest x h
          | claim _ _ _ _ _ _ _ _ _ q =>
            rcases List.mem_cons.1 h with rfl | h
            · obtain ⟨k,member,placed⟩ := (good s (by simp)).1.provider
              exact ⟨_,by rw [target_exact member target]; exact placed⟩
            · exact ih p q rest x h
    exact sub picked claims fun s h => good s (List.mem_of_mem_take h)
  -- The references that were read, as slots.
  obtain ⟨founds,foundAs,founds_⟩ : ∃ founds : List (List Slot), List.Forall₂ (fun (x : Std.Usize × Std.Usize) f => ∃ o, a.member x.2.val = some o ∧
      Appended a t flags' (fun _ => none) x.2 o (hard o) f) claimed founds ∧ found = founds.map fun f => f.map Slot.entry := by
    clear * - finds loads w shadow at0
    induction finds with
    | nil => exact ⟨[],.nil,rfl⟩
    | @cons x es out found one _ ih =>
      obtain ⟨founds,h1,h2⟩ := ih fun y h => loads y (by simp [h])
      obtain ⟨o,obj⟩ := loads x (by simp)
      obtain ⟨row,symbols,_,reads⟩ := w.rows _ _ obj
      obtain ⟨o_,call,what⟩ := one
      cases ok_inj (call.symm.trans symbols)
      obtain ⟨causes,entries,n,size,run,rfl⟩ := what
      have count : n.val = min row.1.val.length row.2.2.val.length := by
        rw [size]
        simp only [core.cmp.impls.OrdUsize.min]
        split <;> simp_all [Slice.len]; omega
      obtain ⟨ls,given,list⟩ := range_gives n (min row.1.val.length row.2.2.val.length) 0#usize (by rw [count]; simp)
      obtain ⟨entries',causes1,new,e,all,adds⟩ := rows_exact (own := fun _ => none) names ServeStep.range given (reads ls (by rw [list,List.range_eq_range']; rfl))
        (fun _ _ _ _ => PickNotes.unshadowed shadow) (fun _ _ e h => (at0.shared _ e h).mp) (fun _ _ _ _ _ _ _ h => by cases h) run
      cases e
      refine ⟨new :: founds,.cons ⟨o,obj,adds⟩ h1,?_⟩
      rw [h2,all]; simp
  have flat : ∀ q ∈ (slots.take (head'.val - head.val)).map Slot.entry, q.upgrade_common = false := by
    intro q h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.1 h
    exact (good s (List.mem_of_mem_take hs)).1.kind
  obtain ⟨all,addss,at_,known',mores,_,drain⟩ := serve_exact (start := start) members m raise w at0 (cE := last) (last := flags') (done := []) (live := live) (by rw [← reports]; exact silent) picked claims flat (fun j => by simp)
    (fun s h => good s (List.mem_of_mem_take h)) (by
      intro j s h after
      have h : slots[j]? = some s := by
        have lt : j < (slots.take (head'.val - head.val)).length := (List.getElem?_eq_some_iff.1 h).1
        rw [List.length_take] at lt
        rwa [List.getElem?_take_of_lt (by omega)] at h
      cases j with
      | zero => rfl
      | succ j =>
        have := early s (List.mem_of_getElem? (i := j) (by rw [List.getElem?_tail]; exact h))
        rw [this] at after; cases after) (fun _ => ⟨rfl,rfl,rfl⟩) (fun _ s h => shared s (by
          have lt : 0 < (slots.take (head'.val - head.val)).length := (List.getElem?_eq_some_iff.1 h).1
          rw [List.length_take] at lt
          rwa [List.getElem?_take_of_lt (by omega)] at h)) (by simpa using at0) rfl .nil (by simpa using known) raised marks (by
      intro j s off i o h mem e obj
      have h : slots[j]? = some s := by
        have lt : j < (slots.take (head'.val - head.val)).length := (List.getElem?_eq_some_iff.1 h).1
        rw [List.length_take] at lt
        rwa [List.getElem?_take_of_lt (by omega)] at h
      obtain ⟨x,hx,ready⟩ : ∃ x, u[j]? = some x ∧ Ready a start place x s := by
        clear * - each h
        induction each generalizing j with
        | nil => simp at h
        | cons one _ ih =>
          cases j with
          | zero => simp at h; subst h; exact ⟨_,rfl,one⟩
          | succ j => simpa using ih j (by simpa using h)
      have origin := ready.origin
      cases x with
      | none => exact .inl origin
      | some y => exact .inr (calm.onward off i y o _ mem (by rw [e]; simpa using hx) obj origin)) foundAs (by
      intro pre x post o e obj d md h n hn many p cl own'
      obtain ⟨k,hk,label_⟩ := ProviderPick.key_exact n
      rw [← own_] at own'
      refine calm.quiet pre x post o e obj d md n k hn hk ?_ n hn many p cl own'
      rcases h with served | ⟨i,mi,q,hq,provides⟩
      · refine .inl ⟨Bool,⟨fun b _ => ok b⟩,false,?_⟩
        obtain ⟨b,run,iff_⟩ := DrainChoice.unmet_exact (⟨fun b _ => ok b⟩ : core.ops.function.FnOnce Bool Unit Bool) false (at0.bytes _ (⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩ : Entry) hn)
          (w.plain _ ((w.seated.members _).2 ⟨_,obj⟩) d (List.mem_filter.1 md).1) (.inr rfl)
        cases b with
        | false => exact run
        | true => exact (iff_.1 rfl served).elim
      · exact .inr ⟨i,by simpa using mi,(w.defs _ _ hq _ _ _ hn label_).2 provides⟩)
  have kept := kept_exact members m raise w at0 at_ size mores foundAs (every := found) (fun f h => by rw [founds_]; exact List.mem_map_of_mem h) .nil (by simp) (by
    intro x h o obj
    have on : flags'.val[x.2.val]? = some true := by
      rw [marks]
      exact marked_mem (List.mem_map_of_mem h) (at0.inside _ _ obj)
    exact (at_.flag _ _ obj).1 on)
  rw [← founds_] at kept
  rw [kept]
  have goodAdds : List.Forall₂ (fun (x : Std.Usize × Std.Usize) l => ∀ s ∈ l, Ready a start place (some x.2) s ∧ s.entry.after_provider = false) claimed addss := by
    clear * - mores
    generalize ([] : List Object) = done at mores
    induction mores with
    | nil => exact .nil
    | cons _ h _ _ ih => exact .cons h ih
  refine ⟨live ++ all,(addss.map fun l => l.filter fun s => ¬Reached flags' s).flatten,at_,fun k e v j cl he many hv g => known' k e v j cl he many hv ((same v).symm.trans g),?_,?_,?_,?_⟩
  · rw [List.map_flatten,List.map_map]; rfl
  · intro s h
    obtain ⟨l,hl,h⟩ := List.mem_flatten.1 h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.1 hl
    have h := (List.mem_filter.1 h).1
    clear hl
    have hl := hk
    clear * - goodAdds hl h
    induction goodAdds with
    | nil => cases hl
    | cons one _ ih =>
      rcases List.mem_cons.1 hl with rfl | hl
      · exact (one s h).2
      · exact ih hl
  · clear * - goodAdds
    induction goodAdds with
    | nil => exact .nil
    | @cons x l out addss one _ ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.flatten_cons,List.length_map]
      refine List.rel_append ?_ ih
      have : ∀ s ∈ l.filter (fun s => ¬Reached flags' s), Ready a start place (some x.2) s := fun s h => (one s (List.mem_filter.1 h).1).1
      have aux : ∀ k : List Slot, (∀ s ∈ k, Ready a start place (some x.2) s) → List.Forall₂ (Ready a start place) (List.replicate k.length (some x.2)) k := by
        intro k
        induction k with
        | nil => exact fun _ => .nil
        | cons s k ih => exact fun h => .cons (h s (by simp)) (ih fun s' m => h s' (by simp [m]))
      exact aux _ this
  · intro others result h
    rw [own_] at h
    have whole := thin at_ (l := addss.flatten) (x := slots.drop (head'.val - head.val) ++ others) (start := start) (place := place) (by
      intro s h
      obtain ⟨l,hl,h⟩ := List.mem_flatten.1 h
      clear * - goodAdds hl h
      induction goodAdds with
      | nil => cases hl
      | cons one _ ih =>
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨(one s h).1.toStands,(one s h).2⟩
        · exact ih hl) (by rw [List.filter_flatten]; exact h)
    have := drain (slots.drop (head'.val - head.val) ++ others) result whole
    rw [← List.append_assoc,List.take_append_drop,List.append_nil] at this
    exact this
#print axioms batch_exact
end
end SegmentServe

import SettleRun

/-! The loop of the drain is a run of the model `Drain`. The queue of the Rust drain has only entries, so the proof keeps beside it
the input that each entry came from (`Traced`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open LinkResolve (Object Demand Owners Provides Shelf Place Lazy demands)
namespace DrainLoop
open DrainRun AppendRows DrainStep SettleRun
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
open ProviderPick (number several)
variable {σ : Type} [Foreign σ] [Calls σ]

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)

/-- The inputs that the entries come from. `none` stands for a file of the command. A step that queues entries has just loaded
the member that they come from. -/
def grown (t : Table) (s s' : State (σ := σ)) (from_ : List (Option Std.Usize)) (from' : List (Option Std.Usize)) : Prop :=
  s'.queue.val.length = s.queue.val.length ∧ from' = from_ ∨ ∃ q i, s.queue.val[s.head.val]? = some q ∧ q.wanted t s.flags = ok (some i) ∧
    from' = from_ ++ List.replicate (s'.queue.val.length - s.queue.val.length) (some i)

/-- The steps with the inputs. -/
inductive Traced : Table → State (σ := σ) → List (Option Std.Usize) → Table → State (σ := σ) → List (Option Std.Usize) → Prop
  | nil {t s u} : Traced t s u t s u
  | cons {t s u t1 s1 u1 t2 s2 u2} : Step members names m rename why raise t s t1 s1 → grown t s s1 u u1 → Traced t1 s1 u1 t2 s2 u2 → Traced t s u t2 s2 u2

theorem Traced.trans {t s u t1 s1 u1 t2 s2 u2} (h : Traced (σ := σ) members names m rename why raise t s u t1 s1 u1)
    (g : Traced members names m rename why raise t1 s1 u1 t2 s2 u2) : Traced members names m rename why raise t s u t2 s2 u2 := by
  induction h with
  | nil => exact g
  | cons one two _ ih => exact .cons one two (ih g)

/-- Every run of steps has such inputs. -/
theorem traced {t s t' s'} (h : Steps (σ := σ) members names m rename why raise t s t' s') : ∀ u, ∃ u', Traced members names m rename why raise t s u t' s' u' := by
  induction h with
  | nil => exact fun u => ⟨u,.nil⟩
  | @cons t s t1 s1 t2 s2 one _ ih =>
    intro u
    have : ∃ u1, grown t s s1 u u1 := by
      cases one with
      | idle a b c d => exact ⟨u,.inl ⟨rfl,rfl⟩⟩
      | refuse a b c d e => exact ⟨u,.inl ⟨rfl,rfl⟩⟩
      | load a b c d e f g _ => exact ⟨_,.inr ⟨_,_,a,d,rfl⟩⟩
      | other _ => exact ⟨u,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨u1,g⟩ := this
    obtain ⟨u2,rest⟩ := ih u1
    exact ⟨u2,.cons one g rest⟩

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}

/-- The entry is for the demand, its member has the name, and `u` is the input that it comes from. -/
structure Ready (a : Archives) (start : List Object) (place : Object → Place) (u : Option Std.Usize) (s : Slot) : Prop extends Stands a start place s where
  gives : Provides s.demand.ref.key (chosen a s.user s.demand)
  origin : match u with | none => s.user ∈ start | some i => a.file i.val = some s.user

/-- The slots stand for the rest of the queue. -/
def Rest (a : Archives) (start : List Object) (place : Object → Place) (s : State (σ := σ)) (u : List (Option Std.Usize)) (slots : List Slot) : Prop :=
  u.length = s.queue.val.length ∧ slots.map Slot.entry = s.queue.val.drop s.head.val ∧ List.Forall₂ (Ready a start place) (u.drop s.head.val) slots

/-- What is assumed about the inputs, whatever the drain does. `raises` says that `raise` puts the names of the member in the table,
with the flag set. The rows of a member name what the file defines and needs. -/
structure World (a : Archives) (us : List (List Shelf)) (place : Object → Place) : Prop where
  seated : Seated a us place
  base : Built a a.base
  distinct : Distinct a
  neutral : Neutral (σ := σ) M members
  leads : ∀ t live flags, At a t live flags → Leads (σ := σ) a t
  plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false
  rows : ∀ (i : Std.Usize) o, a.member i.val = some o → ∃ row, members.call m i = ok (some row) ∧ (∀ t, Names (σ := σ) a t row o) ∧
    ∀ rs : List Std.Usize, rs.map (·.val) = List.range (min row.1.val.length row.2.2.val.length) → Reads a row.1 row.2.2 rs (hard o)
  raises : ∀ t live (flags flags' : Slice Bool) (i : Std.Usize) o row later, At a t live flags → a.member i.val = some o → members.call m i = ok (some row) →
    raise t row later → flags'.val = flags.val.set i.val true → At a later (live ++ [o]) flags'
  shadow : ∀ (c : Chosen (σ := σ)) order (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) e i (h : F), Chosen.group_shadow inst c order e i h ≠ ok true

/-- What is assumed about this run. `V` holds of each state that the drain visits, with the inputs of its entries. No name is
contested, and no reference leads back to an archive that GNU ld has passed. A reference that comes after its first provider in the
same group is dropped only if its member is loaded: otherwise the drain reports the name. -/
structure Calm (a : Archives) (V : Table → State (σ := σ) → List (Option Std.Usize) → Prop) : Prop where
  step : ∀ {t s u t' s' u'}, V t s u → Step members names m rename why raise t s t' s' → grown t s s' u u' → V t' s' u'
  silent : ∀ {t s u}, V t s u → s.chosen.contested.1 = false
  onward : ∀ {t s u}, V t s u → ∀ q (i j : Std.Usize) o p, s.queue.val[s.head.val]? = some q →
    q.wanted t s.flags = ok (some i) → u[s.head.val]? = some (some j) → a.member i.val = some o → a.file j.val = some p → ¬Back a o p
  quiet : ∀ {t s u t' s' u'}, V t s u → Step members names m rename why raise t s t' s' → grown t s s' u u' →
    ∀ q (i : Std.Usize) o, s.queue.val[s.head.val]? = some q → q.wanted t s.flags = ok (some i) → a.member i.val = some o →
      ∀ d ∈ hard o, Quiet a t' (ownOf a s'.chosen) i o d
  shared : ∀ {t s u}, V t s u → ∀ q, s.queue.val[s.head.val]? = some q → q.wanted t s.flags = ok none → q.after_provider = true → q.in_group = true →
    ∃ k, q.member = some k ∧ s.flags.val[number k]? = some true

/-- The entries that a loaded member adds. -/
theorem new_ready (s : Seated a us place) (base : Built a a.base) (plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false)
    {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o)
    {ds : List Demand} {qs : List Slot} (sub : ∀ d ∈ ds, d ∈ hard o) (run : Appended a t flags own i o ds qs) : ∀ q ∈ qs, Ready a start place (some i) q := by
  have file := at_.sub _ _ here
  have flat : ∀ d ∈ ds, d.upgrade = false := fun d m => plain o ((s.members o).2 ⟨_,here⟩) d (List.mem_filter.1 (sub d m)).1
  intro q mem
  have st := (appended_exact (start := start) (reg := []) s base at_ here run flat).2 q mem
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
        obtain ⟨F,inst,hidden,b,_,rest⟩ := one
        cases b with
        | false => rw [ite_eq_right (by decide)] at rest; rw [rest.1] at mem; cases mem
        | true =>
          rw [ite_eq_left rfl] at rest
          obtain ⟨l,r,made,rfl⟩ := rest
          obtain ⟨m,p,pick,place_,offer,_⟩ := at_.pick s e file
          obtain ⟨r',made',shape⟩ := MemberReference.queued flags l pick (at_.inside _ p place_) at_.free
          cases ok_inj (made'.symm.trans made)
          rcases shape with ⟨_,rfl⟩ | ⟨_,q',rfl,new⟩
          · cases mem
          · cases List.mem_singleton.1 mem
            refine ⟨st,?_,file⟩
            have pick_ := pick
            rw [at_.steady] at pick_
            change Provides d.ref.key (chosen a o d)
            rw [chosen_eq s file e pick_ place_]
            exact offer
    · exact ih mem

/-- An entry that wants a member wants the one its slot names, and that member is not loaded. -/
theorem wanted_slot {t : Table} {live : List Object} {flags : Slice Bool} (at_ : At a t live flags) {q : Slot} (st : Stands a start place q) {i : Std.Usize}
    (want : q.entry.wanted t flags = ok (some i)) : a.member i.val = some (chosen a q.user q.demand) := by
  obtain ⟨m,hm,place_⟩ := st.provider
  obtain ⟨res,run,shape,_⟩ := DrainChoice.wanted_exact (at_.bytes _ q.entry st.entry) at_.plain st.plain st.kind hm flags (at_.inside _ _ place_)
  cases ok_inj (run.symm.trans want)
  obtain ⟨j,e,num⟩ := shape.resolve_left (by simp)
  cases e
  rw [num]; exact place_

/-- **A drain that gets to the end of its queue is a run of the model.** References that wait elsewhere (`others`) can follow. -/
theorem steps_exact (w : World (σ := σ) members m raise a us place) {V : Table → State (σ := σ) → List (Option Std.Usize) → Prop}
    (calm : Calm members names m rename why raise a V) {t s u t' s' u'} (run : Traced members names m rename why raise t s u t' s' u') :
    V t s u → s'.queue.val.length ≤ s'.head.val → s.head.val ≤ s.queue.val.length → ∀ {live slots}, At a t live s.flags → Known a live s.chosen →
      Rest a start place s u slots → ∃ live', s'.head.val = s'.queue.val.length ∧ u'.length = s'.queue.val.length ∧ V t' s' u' ∧ At a t' live' s'.flags ∧ Known a live' s'.chosen ∧ ∀ others result,
        Drain a start live' others (ownOf a s'.chosen) result → Drain a start live (slots ++ others) (ownOf a s.chosen) result := by
  induction run with
  | nil =>
    intro before over within live slots at_ known rest
    have none_ : slots = [] := by
      have := congrArg List.length rest.2.1
      simp only [List.length_map,List.length_drop] at this
      exact List.length_eq_zero_iff.1 (by omega)
    subst none_
    exact ⟨live,by omega,rest.1,before,at_,known,fun _ _ h => h⟩
  | @cons t s u t1 s1 u1 t2 s2 u2 one grow two ih =>
    intro before over within live slots at_ known ⟨long,entries,each⟩
    have after := calm.step before one grow
    have first : ∀ {q}, s.queue.val[s.head.val]? = some q → ∃ slot more x, slots = slot :: more ∧ slot.entry = q ∧ u[s.head.val]? = some x ∧ Ready a start place x slot ∧
        more.map Slot.entry = s.queue.val.drop (s.head.val + 1) ∧ List.Forall₂ (Ready a start place) (u.drop (s.head.val + 1)) more := by
      intro q here
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.1 here
      rw [List.drop_eq_getElem_cons lt,eq] at entries
      cases slots with
      | nil => cases entries
      | cons slot more =>
        simp only [List.map_cons,List.cons.injEq] at entries
        have lu : s.head.val < u.length := by omega
        rw [List.drop_eq_getElem_cons lu] at each
        cases each with | cons r rs =>
        exact ⟨slot,more,_,rfl,entries.1,List.getElem?_eq_getElem lu,r,entries.2,rs⟩
    have room : ∀ {q}, s.queue.val[s.head.val]? = some q → s.head.val + 1 ≤ s.queue.val.length := fun h => (List.getElem?_eq_some_iff.1 h).1
    cases one with
    | @idle q h here flat next want =>
      obtain ⟨slot,more,x,rfl,rfl,_,ready,tail,rs⟩ := first here
      have u' : u1 = u := by
        rcases grow with g | ⟨q',i,hq,hw,_⟩
        · exact g.2
        · cases Option.some.inj (here.symm.trans hq); rw [want] at hw; cases ok_inj hw
      subst u'
      obtain ⟨live',end_,end1,end2,at',known',drain⟩ := ih after over (by have := room here; show h.val ≤ s.queue.val.length; omega) at_ known ⟨long,by rw [next]; exact tail,by rw [next]; exact rs⟩
      refine ⟨live',end_,end1,end2,at',known',fun others result h => .drop at_ want (fun late group => ?_) (drain _ _ h)⟩
      obtain ⟨k,hk,on⟩ := calm.shared before _ here want late group
      obtain ⟨k',hk',place_⟩ := ready.provider
      cases Option.some.inj (hk.symm.trans hk')
      exact (at_.flag _ _ place_).1 on
    | @refuse q admitted h i here flat next want admits =>
      obtain ⟨slot,more,x,rfl,rfl,_,ready,tail,rs⟩ := first here
      have u' : u1 = u := by
        rcases grow with g | ⟨q',i,_,_,g⟩
        · exact g.2
        · rw [g]; simp
      subst u'
      have silent := calm.silent after
      have known' : Known a live admitted := by
        intro k e v j cl he many hv got_
        obtain ⟨multi,hm,what⟩ := ClaimStep.admits_exact flat admits
        cases multi with
        | false => simp at what
        | true =>
          simp only [ite_true] at what
          obtain ⟨n,_,j',cl',there,what⟩ := what
          split at what
          · simp at what
          · rename_i other
            obtain ⟨_,_,_,_,all⟩ := what
            rw [all] at got_
            split at got_
            · rename_i same
              subst same
              simp only [Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at got_
              obtain ⟨rfl,rfl⟩ := got_
              cases g : ClaimStep.got s.chosen v with
              | none => rw [g] at there; cases there; exact (other rfl).elim
              | some y => rw [g] at there; cases there; exact known k e v _ _ he many hv g
            · exact known k e v j cl he many hv got_
      obtain ⟨live',end_,end1,end2,at',known2,drain⟩ := ih after over (by have := room here; show h.val ≤ s.queue.val.length; omega) at_ known' ⟨long,by rw [next]; exact tail,by rw [next]; exact rs⟩
      exact ⟨live',end_,end1,end2,at',known2,fun others result h =>
        refuse_exact w.seated at_ known ready.entry flat want (wanted_slot at_ ready.toStands want) admits silent (drain _ _ h)⟩
    | @load q admitted later chosen' causes' queue' flags' h i here flat next want admits takes raised still =>
      obtain ⟨slot,more,x,rfl,rfl,hx,ready,tail,rs⟩ := first here
      have member := wanted_slot at_ ready.toStands want
      obtain ⟨row,symbols,defs,reads⟩ := w.rows _ _ member
      have at' := w.raises _ _ _ flags' _ _ _ _ at_ member symbols (raised row symbols) takes.flag
      have passed : slot.user ∈ start ∨ ¬Back a (chosen a slot.user slot.demand) slot.user := by
        have origin := ready.origin
        cases x with
        | none => exact .inl origin
        | some j => exact .inr (calm.onward before _ _ _ _ _ here want hx member origin)
      obtain ⟨new,all,known',adds,drains⟩ := load_exact (start := start) w.neutral w.seated w.base w.distinct (w.leads _ _ _ at_) at_ known ready.entry flat want member ready.gives passed
        admits takes symbols (defs t) (calm.silent after) at' reads (fun F inst e h => w.shadow _ _ F inst e _ h) (calm.quiet before (.load here flat next want admits takes raised still) grow _ _ _ here want member)
      have inside : s.head.val + 1 ≤ s.queue.val.length := (List.getElem?_eq_some_iff.1 here).1
      have u' : u1 = u ++ List.replicate new.length (some i) := by
        have size : queue'.val.length - s.queue.val.length = new.length := by rw [all]; simp
        rcases grow with ⟨g,g'⟩ | ⟨q',i',hq,hw,g⟩
        · have g : queue'.val.length = s.queue.val.length := g
          have : new.length = 0 := by omega
          rw [this,g']; simp
        · cases Option.some.inj (here.symm.trans hq)
          cases ok_inj (want.symm.trans hw)
          rw [g]; exact congrArg _ (congrArg (List.replicate · _) size)
      subst u'
      have readys := new_ready (start := start) w.seated w.base w.plain at' member (fun _ h => h) adds
      obtain ⟨live',end_,end1,end2,at2,known2,drain⟩ := ih (slots := more ++ new) after over (by show h.val ≤ queue'.val.length; rw [all,next,List.length_append]; omega) at' known' (by
        refine ⟨?_,?_,?_⟩
        · show _ = queue'.val.length
          rw [all]; simp [long]
        · show _ = queue'.val.drop h.val
          rw [next,all,List.drop_append_of_le_length inside,List.map_append,tail]
        · show List.Forall₂ _ (List.drop h.val _) _
          rw [next,List.drop_append_of_le_length (by omega)]
          refine List.rel_append rs ?_
          clear * - readys
          induction new with
          | nil => exact .nil
          | cons q qs ih => exact .cons (readys q (by simp)) (ih fun q' m => readys q' (by simp [m])))
      refine ⟨live',end_,end1,end2,at2,known2,fun others result h => drains (more ++ others) _ (.order ?_ (drain _ _ h))⟩
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := others)).append_left more
    | @other chosen causes same =>
      have u' : u1 = u := by
        rcases grow with g | ⟨q',i,_,_,g⟩
        · exact g.2
        · rw [g]; simp
      subst u'
      have known' : Known a live chosen := fun k e v j cl he many hv g => known k e v j cl he many hv ((same.claims v).symm.trans g)
      obtain ⟨live',end_,end1,end2,at',known2,drain⟩ := ih after over within at_ known' ⟨long,entries,each⟩
      exact ⟨live',end_,end1,end2,at',known2,fun others result h => own_same same.claims ▸ drain _ _ h⟩
#print axioms steps_exact

omit [Foreign σ] [Calls σ] in
/-- The model only adds files. -/
theorem adds_only {live queue own result} (run : Drain a start live queue own result) : ∃ xs, result = live ++ xs := by
  induction run with
  | done => exact ⟨[],by simp⟩
  | order _ _ ih => exact ih
  | drop _ _ _ _ ih => exact ih
  | refuse _ _ _ _ _ _ _ _ ih => exact ih
  | load _ _ _ _ _ _ _ _ _ _ _ ih => obtain ⟨xs,h⟩ := ih; exact ⟨_,by rw [h,List.append_assoc]⟩

end
end DrainLoop

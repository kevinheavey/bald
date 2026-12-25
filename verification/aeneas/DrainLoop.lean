import SettleRun
import SegmentServe
import DrainKeeps

/-! The loop of the drain is a run of the model `Drain`. The queue of the Rust drain has only entries, so the proof keeps beside it
the input that each entry came from (`Traced`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open LinkResolve (Object Demand Owners Provides Shelf Place Lazy demands)
namespace DrainLoop
open DrainRun AppendRows DrainStep SettleRun SegmentServe
open SegmentClaims (Batch Raised)
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
open ProviderPick (number several)
variable {σ : Type} [Foreign σ] [Calls σ]

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)

/-- The steps, with the inputs that the entries of the queue come from. `none` stands for a file of the command. -/
inductive Traced : Table → State (σ := σ) → List (Option Std.Usize) → Table → State (σ := σ) → List (Option Std.Usize) → Prop
  | nil {t s u} : Traced t s u t s u
  | cons {t s u t1 s1 t2 s2 u2 new} : Step members names m rename why raise t s t1 s1 new → Traced t1 s1 (u ++ new) t2 s2 u2 → Traced t s u t2 s2 u2

theorem Traced.trans {t s u t1 s1 u1 t2 s2 u2} (h : Traced (σ := σ) members names m rename why raise t s u t1 s1 u1)
    (g : Traced members names m rename why raise t1 s1 u1 t2 s2 u2) : Traced members names m rename why raise t s u t2 s2 u2 := by
  induction h with
  | nil => exact g
  | cons one _ ih => exact .cons one (ih g)

/-- Every run of steps has such inputs. -/
theorem traced {t s t' s'} (h : Steps (σ := σ) members names m rename why raise t s t' s') : ∀ u, ∃ u', Traced members names m rename why raise t s u t' s' u' := by
  induction h with
  | nil => exact fun u => ⟨u,.nil⟩
  | cons one _ ih =>
    intro u
    obtain ⟨u2,rest⟩ := ih _
    exact ⟨u2,.cons one rest⟩

theorem traced_kept {t s u t' s' u'} (h : Traced (σ := σ) members names m rename why raise t s u t' s' u') : DrainKeeps.Kept s.chosen s'.chosen := by
  induction h with
  | nil => exact .refl _
  | cons one _ ih => exact (DrainKeeps.step_kept members names m rename why raise one).trans ih

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}

/-- The slots stand for the rest of the queue. Only the first can come after its first provider: Rust queues such a reference alone. -/
def Rest (a : Archives) (start : List Object) (place : Object → Place) (s : State (σ := σ)) (u : List (Option Std.Usize)) (slots : List Slot) : Prop :=
  u.length = s.queue.val.length ∧ slots.map Slot.entry = s.queue.val.drop s.head.val ∧ List.Forall₂ (Ready a start place) (u.drop s.head.val) slots ∧
    ∀ q ∈ slots.tail, q.entry.after_provider = false

/-- What is assumed about this run. `V` holds of each state that the drain visits, with the inputs of its entries. No
reference leads back to an archive that GNU ld has passed. A reference that comes after its first provider in the
same group is dropped only if its member is loaded: otherwise the drain reports the name. -/
structure Calm (a : Archives) (V : Table → State (σ := σ) → List (Option Std.Usize) → Prop) : Prop where
  step : ∀ {t s u t' s' new}, V t s u → Step members names m rename why raise t s t' s' new → V t' s' (u ++ new)
  onward : ∀ {t s u}, V t s u → ∀ q (i j : Std.Usize) o p, s.queue.val[s.head.val]? = some q →
    q.wanted t s.flags = ok (some i) → u[s.head.val]? = some (some j) → a.member i.val = some o → a.file j.val = some p → ¬Back a o p
  quiet : ∀ {t s u t' s' new}, V t s u → Step members names m rename why raise t s t' s' new → s'.head.val = s.head.val + 1 →
    ∀ q (i : Std.Usize) o, s.queue.val[s.head.val]? = some q → q.wanted t s.flags = ok (some i) → a.member i.val = some o →
      ∀ d ∈ hard o, Quiet a t' (ownOf a s'.chosen) i o d
  shared : ∀ {t s u}, V t s u → ∀ q, s.queue.val[s.head.val]? = some q → q.wanted t s.flags = ok none → q.after_provider = true → q.in_group = true →
    ∃ k, q.member = some k ∧ s.flags.val[number k]? = some true
  segment : ∀ {t s u later claimed added} {h : Std.Usize} {c q f}, V t s u → Batch members names m rename why t later s.head s.chosen s.queue s.flags h c q f claimed added →
    Segment members m a t (u.drop s.head.val) c claimed

/-- **A drain that gets to the end of its queue is a run of the model.** At the end no name is contested, and at the start no input in a
group defines a name after its first provider: no step changes that (`DrainKeeps`). References that wait elsewhere (`others`) can follow. -/
theorem steps_exact (w : World (σ := σ) members m raise a us place) {V : Table → State (σ := σ) → List (Option Std.Usize) → Prop}
    (calm : Calm members names m rename why raise a V) {t s u t' s' u'} (run : Traced members names m rename why raise t s u t' s' u') :
    V t s u → s'.chosen.contested.1 = false → s.chosen.group_shadows.entries = [] → s'.queue.val.length ≤ s'.head.val → s.head.val ≤ s.queue.val.length → ∀ {live slots}, At a t live s.flags → Known a live s.chosen →
      Rest a start place s u slots → ∃ live', s'.head.val = s'.queue.val.length ∧ u'.length = s'.queue.val.length ∧ V t' s' u' ∧ At a t' live' s'.flags ∧ Known a live' s'.chosen ∧ ∀ others result,
        Drain a start live' others (ownOf a s'.chosen) result → Drain a start live (slots ++ others) (ownOf a s.chosen) result := by
  induction run with
  | nil =>
    intro before _ _ over within live slots at_ known rest
    have none_ : slots = [] := by
      have := congrArg List.length rest.2.1
      simp only [List.length_map,List.length_drop] at this
      exact List.length_eq_zero_iff.1 (by omega)
    subst none_
    exact ⟨live,by omega,rest.1,before,at_,known,fun _ _ h => h⟩
  | @cons t s u t1 s1 t2 s2 u2 new_ one two ih =>
    intro before silent_ shadow_ over within live slots at_ known ⟨long,entries,each,early⟩
    have after := calm.step before one
    have kept := DrainKeeps.step_kept members names m rename why raise one
    have quiet_ : s1.chosen.contested.1 = false := Bool.eq_false_iff.mpr fun x => by
      have := (traced_kept members names m rename why raise two).1 x
      rw [silent_] at this; cases this
    have hidden_ : s1.chosen.group_shadows.entries = [] := by rw [kept.2]; exact shadow_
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
    | @idle _ q h here flat next want =>
      obtain ⟨slot,more,x,rfl,rfl,_,ready,tail,rs⟩ := first here
      rw [List.append_nil] at after ih
      obtain ⟨live',end_,end1,end2,at',known',drain⟩ := ih after silent_ hidden_ over (by have := room here; show h.val ≤ s.queue.val.length; omega) at_ known ⟨long,by rw [next]; exact tail,by rw [next]; exact rs,fun q h => early q (by simpa using List.mem_of_mem_tail h)⟩
      refine ⟨live',end_,end1,end2,at',known',fun others result h => .drop at_ want (fun late group => ?_) (drain _ _ h)⟩
      obtain ⟨k,hk,on⟩ := calm.shared before _ here want late group
      obtain ⟨k',hk',place_⟩ := ready.provider
      cases Option.some.inj (hk.symm.trans hk')
      exact (at_.flag _ _ place_).1 on
    | @refuse _ q admitted h i here flat next want admits =>
      obtain ⟨slot,more,x,rfl,rfl,_,ready,tail,rs⟩ := first here
      rw [List.append_nil] at after ih
      have silent := quiet_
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
      obtain ⟨live',end_,end1,end2,at',known2,drain⟩ := ih after silent_ hidden_ over (by have := room here; show h.val ≤ s.queue.val.length; omega) at_ known' ⟨long,by rw [next]; exact tail,by rw [next]; exact rs,fun q h => early q (by simpa using List.mem_of_mem_tail h)⟩
      exact ⟨live',end_,end1,end2,at',known2,fun others result h =>
        refuse_exact w.seated at_ at_.order known ready.entry flat want (wanted_slot at_ ready.toStands want) admits silent (drain _ _ h)⟩
    | @load _ q admitted later chosen' causes' queue' flags' h i here flat next want admits takes raised still =>
      obtain ⟨slot,more,x,rfl,rfl,hx,ready,tail,rs⟩ := first here
      have member := wanted_slot at_ ready.toStands want
      obtain ⟨row,symbols,defs,reads⟩ := w.rows _ _ member
      have at' := w.raises _ _ _ flags' _ _ _ _ at_ member symbols (raised row symbols) takes.flag
      have passed : slot.user ∈ start ∨ ¬Back a (chosen a slot.user slot.demand) slot.user := by
        have origin := ready.origin
        cases x with
        | none => exact .inl origin
        | some j => exact .inr (calm.onward before _ _ _ _ _ here want hx member origin)
      obtain ⟨new,all,known',adds,drains⟩ := load_exact (start := start) w.seated w.base w.distinct (leads_exact at_.toBuilt) at_ known ready.entry flat want member ready.gives passed
        admits takes symbols (defs t at_.toBuilt) quiet_ at' reads hidden_ (calm.quiet before (.load here flat next want admits takes raised still) next _ _ _ here want member)
      have inside : s.head.val + 1 ≤ s.queue.val.length := (List.getElem?_eq_some_iff.1 here).1
      have size : queue'.val.length - s.queue.val.length = new.length := by rw [all]; simp
      rw [size] at after ih
      have readys := new_ready (start := start) w.seated w.once w.base w.free w.plain at' member (fun _ h => h) adds
      obtain ⟨live',end_,end1,end2,at2,known2,drain⟩ := ih (slots := more ++ new) after silent_ hidden_ over (by show h.val ≤ queue'.val.length; rw [all,next,List.length_append]; omega) at' known' (by
        refine ⟨?_,?_,?_,?_⟩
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
          | cons q qs ih => exact .cons (readys q (by simp)).1 (ih fun q' m => readys q' (by simp [m]))
        · intro q h
          rcases List.mem_append.1 (List.mem_of_mem_tail h) with h | h
          · exact early q (by simpa using h)
          · exact (readys q h).2)
      refine ⟨live',end_,end1,end2,at2,known2,fun others result h => drains (more ++ others) _ (.order ?_ (drain _ _ h))⟩
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := others)).append_left more
    | @batch _ _ causes' claimed added h chosen' queue' flags' batch raised =>
      obtain ⟨live1,new,at1,known1,news,plain,froms,drains⟩ := batch_exact (start := start) members m raise names rename why w batch at_ known quiet_ hidden_ raised entries each early (by
        intro x hx want late group
        cases slots with
        | nil => simp at hx
        | cons y ys =>
          cases Option.some.inj (show some y = some x from hx)
          have ht : s.queue.val[s.head.val]? = some x.entry := by
            have := congrArg (·[0]?) entries
            simpa using this.symm
          obtain ⟨k,hk,on⟩ := calm.shared before _ ht want late group
          obtain ⟨_,_,_,e,_,_,ready,_⟩ := first ht
          cases e
          obtain ⟨k',hk',place_⟩ := ready.provider
          have same : k = k' := Option.some.inj (hk.symm.trans hk')
          exact (at_.flag _ _ place_).1 (same ▸ on)) (calm.segment before batch)
      have ahead := batch.onward
      have inside := batch.inside
      have size : slots.length = s.queue.val.length - s.head.val := by rw [← List.length_drop,← entries,List.length_map]
      obtain ⟨live',end_,end1,end2,at2,known2,drain⟩ := ih (slots := slots.drop (h.val - s.head.val) ++ new) after silent_ hidden_ over (by show h.val ≤ queue'.val.length; rw [batch.grows,List.length_append]; omega) at1 known1 (by
        refine ⟨?_,?_,?_,?_⟩
        · show _ = queue'.val.length
          rw [List.length_append,long,batch.grows,List.length_append,froms.length_eq,← news,List.length_map]
        · show _ = queue'.val.drop h.val
          rw [batch.grows,List.drop_append_of_le_length inside,List.map_append,news,List.map_drop,entries,List.drop_drop]
          congr 2; omega
        · show List.Forall₂ _ (List.drop h.val _) _
          rw [List.drop_append_of_le_length (by omega)]
          refine List.rel_append ?_ froms
          have := List.forall₂_drop (h.val - s.head.val) each
          rw [List.drop_drop] at this
          rwa [show s.head.val + (h.val - s.head.val) = h.val by omega] at this
        · intro q hq
          have : q ∈ (slots.drop (h.val - s.head.val)).tail ∨ q ∈ new := by
            cases e : slots.drop (h.val - s.head.val) with
            | nil => rw [e] at hq; exact .inr (List.mem_of_mem_tail hq)
            | cons y ys => rw [e] at hq; simpa using hq
          rcases this with h' | h'
          · refine early q ?_
            rw [List.tail_drop] at h'
            rw [← List.drop_one]
            rw [show h.val - s.head.val + 1 = 1 + (h.val - s.head.val) by omega,← List.drop_drop] at h'
            exact List.mem_of_mem_drop h'
          · exact plain q h')
      refine ⟨live',end_,end1,end2,at2,known2,fun others result g => drains others _ (.order ?_ (drain _ _ g))⟩
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := others)).append_left _
#print axioms steps_exact

omit [Foreign σ] [Calls σ] in
/-- The model only adds members. -/
theorem adds_only {live queue own result} (run : Drain a start live queue own result) : ∃ xs, result = live ++ xs ∧ ∀ x ∈ xs, ∃ i, a.member i = some x := by
  induction run with
  | done => exact ⟨[],by simp,by simp⟩
  | order _ _ ih => exact ih
  | drop _ _ _ _ ih => exact ih
  | refuse _ _ _ _ _ _ _ _ ih => exact ih
  | load _ _ here _ _ _ _ _ _ _ _ ih =>
    obtain ⟨xs,h,each⟩ := ih
    refine ⟨_,by rw [h,List.append_assoc],fun x mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · cases List.mem_singleton.1 mem; exact ⟨_,here⟩
    · exact each x mem

end
end DrainLoop

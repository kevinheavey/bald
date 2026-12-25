import FrameMixed
import FrameSerial

/-! What the collector of a small link (`collect_serial`) returns for sections with any CIEs, from what the walk gives of each. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open bald_input_types
open FrameGather (isFde Item items link)
open FrameMixed (Owned Left Picks)
namespace FrameMany
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type}

/-- An FDE that stays, and the key of its CIE. -/
structure Live (K : Type) where
  start : Std.Usize
  stop : Std.Usize
  encoding : Std.U8
  /-- The place of the CIE in the section. -/
  owner : Std.U32
  key : K

/-- The FDEs that stay, in order. `met` has the CIEs before the parts. -/
def lives : List (Std.U32 × CachedCie × K) → List (FrameMixed.Part K) → List (Live K)
  | _, [] => []
  | met, .cie a _ c k :: ps => lives (met ++ [(UScalar.cast .U32 a,c,k)]) ps
  | met, .fde a b o c stays :: ps => match met[c.key.val]?, stays with
    | some m, true => ⟨a,b,c.encoding,o,m.2.2⟩ :: lives met ps
    | _, _ => lives met ps

/-- The collector has this FDE of the section `s`. -/
def Has (s : InputSectionId) (x : Live K) (i : Item K) : Prop :=
  i.file = s ∧ isFde i.record = true ∧ i.record.in_off = UScalar.cast .U32 x.start ∧ i.record.len.val = (x.stop.val-x.start.val) % 2^32 ∧
    i.record.pc_enc = x.encoding ∧ i.key = x.key

theorem survivors_snoc {α : Type} (live : Nat → Bool) (x : α) : ∀ (xs : List α) (a : Nat),
    FrameCies.survivors live a (xs ++ [x]) = FrameCies.survivors live a xs ++ if live (a+xs.length) then [x] else []
  | [], a => by simp [FrameCies.survivors]
  | y :: ys, a => by
    have := survivors_snoc live x ys (a+1)
    simp only [List.cons_append,FrameCies.survivors,this,List.length_cons,show a+(ys.length+1) = a+1+ys.length by omega]
    split <;> simp

/-- The numbers of the records fit those of the CIEs, also after GNU's pruning. -/
theorem numbered (s : InputSectionId) (live : Nat → Bool) : ∀ (ps : List (FrameMixed.Part K)) (met : List (Std.U32 × CachedCie × K)) (rs' : List Rec),
    Owned met ps → Picks live (ps.flatMap FrameMixed.Part.out) rs' →
    ∃ its, items s (FrameCies.survivors live 0 (met.map (·.2.2))) rs' (FrameCies.survivors live met.length (ps.flatMap FrameMixed.Part.keys)) = some its ∧
      List.Forall₂ (Has s) (lives met ps) (its.filter fun i => isFde i.record)
  | [], _, _, _, picks => by
    cases picks
    exact ⟨[],rfl,.nil⟩
  | .cie a b c k :: ps, met, rs', own, picks => by
    obtain ⟨number,_,own⟩ := own
    have no : isFde (FrameParse.record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)) = false := by
      unfold FrameParse.record isFde; cases c.relative <;> rfl
    have ih (rs' : List Rec) (picks : Picks live (ps.flatMap FrameMixed.Part.out) rs') := numbered s live ps (met ++ [(UScalar.cast .U32 a,c,k)]) rs' own picks
    simp only [List.map_append,List.map_cons,List.map_nil,survivors_snoc,List.length_map,Nat.zero_add,List.length_append,List.length_singleton] at ih
    simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,List.singleton_append,FrameCies.survivors] at picks ⊢
    have num : (FrameParse.record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)).payload.val = met.length := number
    cases picks with
    | drop _ dead picks =>
      rw [num] at dead
      obtain ⟨its,run,all⟩ := ih _ picks
      rw [dead] at run ⊢
      exact ⟨its,by simpa using run,all⟩
    | @keep _ r' _ _ yes same _ picks =>
      rw [num] at yes
      obtain ⟨its,run,all⟩ := ih _ picks
      rw [yes] at run ⊢
      have cie : isFde r' = false := by rw [← no]; unfold isFde; rw [same.2.2.2]
      refine ⟨⟨s,r',k⟩ :: its,?_,by rw [List.filter_cons,ite_eq_right (by simp [cie])]; exact all⟩
      simp only [items,cie,Bool.false_eq_true,ite_false,ite_true]
      rw [show FrameCies.survivors live 0 (met.map (·.2.2)) ++ [k] = FrameCies.survivors live 0 (met.map (·.2.2)) ++ if true then [k] else [] from rfl]
      simp only [ite_true] at run ⊢
      rw [run]; rfl
  | .fde a b o c stays :: ps, met, rs', own, picks => by
    obtain ⟨⟨k,here⟩,own⟩ := own
    cases stays with
    | false =>
      obtain ⟨its,run,all⟩ := numbered s live ps met rs' own (by simpa [FrameMixed.Part.out] using picks)
      exact ⟨its,by simpa [FrameMixed.Part.keys] using run,by simpa [lives,here] using all⟩
    | true =>
      simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,ite_true,List.singleton_append,List.nil_append] at picks ⊢
      cases picks with
      | drop no _ _ => simp [FrameParse.record,isFde] at no
      | @keep _ r' _ rs' yes same number picks =>
        obtain ⟨its,run,all⟩ := numbered s live ps met rs' own picks
        have fde : isFde r' = true := by unfold isFde; rw [same.2.2.2]; rfl
        have key : (FrameCies.survivors live 0 (met.map (·.2.2)))[r'.payload.val]? = some k := by
          rw [number]
          exact FrameCies.survives live _ 0 _ _ (by rw [List.getElem?_map]; exact congrArg (Option.map (·.2.2)) here) (by rw [Nat.zero_add]; exact yes)
        refine ⟨⟨s,r',k⟩ :: its,by simp only [items,fde,ite_true,key,run]; rfl,?_⟩
        simp only [lives,here,List.filter_cons,fde,ite_true]
        exact .cons ⟨rfl,fde,same.1,by rw [same.2.1]; rfl,same.2.2.1,rfl⟩ all

/-- What the collector's input has of a section, from what the walk gives: the FDEs that stay, each with the key of its CIE. -/
theorem listed (s : InputSectionId) {ps : List (FrameMixed.Part K)} {rs : List Rec} {ks : List K} (own : Owned [] ps)
    (left : Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) rs ks) :
    ∃ its, items s [] rs ks = some its ∧ List.Forall₂ (Has s) (lives [] ps) (its.filter fun i => isFde i.record) := by
  unfold Left at left
  split at left
  · rename_i none_
    obtain ⟨rfl,rfl⟩ := left
    refine ⟨[],rfl,?_⟩
    have empty : ∀ (ps : List (FrameMixed.Part K)) met, (∀ r ∈ ps.flatMap FrameMixed.Part.out, isFde r = false) → lives met ps = [] := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons p ps ih =>
        intro met no
        have rest := fun met => ih met fun r m => no r (by simp only [List.flatMap_cons,List.mem_append]; exact .inr m)
        cases p with
        | cie a b c k => exact rest _
        | fde a b o c stays =>
          cases stays with
          | false => unfold lives; split <;> simp_all
          | true => have := no _ (by simp only [List.flatMap_cons,FrameMixed.Part.out,ite_true]; exact List.mem_append_left _ List.mem_cons_self); simp [FrameParse.record,isFde] at this
    rw [empty ps [] none_.2]
    exact .nil
  · obtain ⟨live,picks,rfl⟩ := left
    simpa [FrameCies.survivors] using numbered s live ps [] rs own picks

/-- The part of section `s` that the collector's record `i` is. A frame description has the key of the CIE that its pointer names. -/
def From (s : InputSectionId) (ps : List (FrameMixed.Part K)) (i : Item K) : Prop :=
  i.file = s ∧ if isFde i.record then ∃ a b o c a' b', FrameMixed.Part.fde a b o c true ∈ ps ∧ FrameMixed.Part.cie a' b' c i.key ∈ ps ∧ UScalar.cast .U32 a' = o ∧
      i.record.in_off = UScalar.cast .U32 a ∧ i.record.len.val = (b.val-a.val) % 2^32 ∧ i.record.pc_enc = c.encoding
    else ∃ a b c, FrameMixed.Part.cie a b c i.key ∈ ps ∧ i.record.in_off = UScalar.cast .U32 a ∧ i.record.len.val = (b.val-a.val) % 2^32 ∧ i.record.pc_enc = c.encoding ∧
      i.record.kind = if c.relative then .RelativeCie else .Cie

theorem sources (s : InputSectionId) (live : Nat → Bool) (whole : List (FrameMixed.Part K)) : ∀ (ps : List (FrameMixed.Part K)) (met : List (Std.U32 × CachedCie × K))
    (rs' : List Rec) its, Owned met ps → Picks live (ps.flatMap FrameMixed.Part.out) rs' → (∀ p ∈ ps, p ∈ whole) →
    (∀ m ∈ met, ∃ a b, FrameMixed.Part.cie a b m.2.1 m.2.2 ∈ whole ∧ UScalar.cast .U32 a = m.1) →
    items s (FrameCies.survivors live 0 (met.map (·.2.2))) rs' (FrameCies.survivors live met.length (ps.flatMap FrameMixed.Part.keys)) = some its → ∀ i ∈ its, From s whole i
  | [], _, _, _, _, picks, _, _, run => by
    cases picks
    simp only [items,Option.some.injEq] at run
    subst run; simp
  | .cie a b c k :: ps, met, rs', its, own, picks, inside, known, run => by
    obtain ⟨number,_,own⟩ := own
    have here := inside _ List.mem_cons_self
    have ih (rs' : List Rec) its (picks : Picks live (ps.flatMap FrameMixed.Part.out) rs') := sources s live whole ps (met ++ [(UScalar.cast .U32 a,c,k)]) rs' its own picks
      (fun p m => inside p (List.mem_cons_of_mem _ m)) fun m there => (List.mem_append.mp there).elim (known m) fun h => by
        rw [List.mem_singleton.mp h]; exact ⟨a,b,here,rfl⟩
    simp only [List.map_append,List.map_cons,List.map_nil,survivors_snoc,List.length_map,Nat.zero_add,List.length_append,List.length_singleton] at ih
    simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,List.singleton_append,FrameCies.survivors] at picks run
    have num : (FrameParse.record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)).payload.val = met.length := number
    cases picks with
    | drop _ dead picks =>
      rw [num] at dead
      rw [dead] at run
      exact ih _ _ picks (by rw [dead]; simpa using run)
    | @keep _ r' _ _ yes same _ picks =>
      rw [num] at yes
      rw [yes] at run
      have cie : isFde r' = false := by unfold isFde; rw [same.2.2.2]; unfold FrameParse.record; cases c.relative <;> rfl
      simp only [items,cie,Bool.false_eq_true,ite_false,ite_true] at run
      obtain ⟨more,ran,rfl⟩ := Option.map_eq_some_iff.mp run
      intro i m
      rcases List.mem_cons.mp m with rfl | m
      · refine ⟨rfl,?_⟩
        simp only [cie,Bool.false_eq_true,ite_false]
        exact ⟨a,b,c,here,same.1,by rw [same.2.1]; rfl,same.2.2.1,same.2.2.2⟩
      · exact ih _ _ picks (by rw [yes]; exact ran) i m
  | .fde a b o c stays :: ps, met, rs', its, own, picks, inside, known, run => by
    obtain ⟨⟨k,here⟩,own⟩ := own
    have there := inside _ List.mem_cons_self
    have rest := fun p m => inside p (List.mem_cons_of_mem _ m)
    cases stays with
    | false => exact sources s live whole ps met rs' its own (by simpa [FrameMixed.Part.out] using picks) rest known (by simpa [FrameMixed.Part.keys] using run)
    | true =>
      simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,ite_true,List.singleton_append,List.nil_append] at picks run
      cases picks with
      | drop no _ _ => simp [FrameParse.record,isFde] at no
      | @keep _ r' _ rs' yes same number picks =>
        have fde : isFde r' = true := by unfold isFde; rw [same.2.2.2]; rfl
        have key : (FrameCies.survivors live 0 (met.map (·.2.2)))[r'.payload.val]? = some k := by
          rw [number]
          exact FrameCies.survives live _ 0 _ _ (by rw [List.getElem?_map]; exact congrArg (Option.map (·.2.2)) here) (by rw [Nat.zero_add]; exact yes)
        simp only [items,fde,ite_true,key] at run
        obtain ⟨more,ran,rfl⟩ := Option.map_eq_some_iff.mp run
        intro i m
        rcases List.mem_cons.mp m with rfl | m
        · refine ⟨rfl,?_⟩
          simp only [fde,ite_true]
          obtain ⟨a',b',cie,at_⟩ := known _ (List.mem_of_getElem? here)
          exact ⟨a,b,o,c,a',b',there,cie,at_,same.1,by rw [same.2.1]; rfl,same.2.2.1⟩
        · exact sources s live whole ps met rs' more own picks rest known ran i m

/-- **Each record comes from its section.** -/
theorem picked (s : InputSectionId) {ps : List (FrameMixed.Part K)} {rs : List Rec} {ks : List K} {its} (own : Owned [] ps)
    (left : Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) rs ks) (run : items s [] rs ks = some its) :
    ∀ i ∈ its, From s ps i := by
  unfold Left at left
  split at left
  · obtain ⟨rfl,rfl⟩ := left
    simp only [items,Option.some.injEq] at run
    subst run; simp
  · obtain ⟨live,picks,rfl⟩ := left
    exact sources s live ps ps [] rs its own picks (fun _ m => m) (by simp) (by simpa [FrameCies.survivors] using run)

/-- What the walk gave of a section. -/
def Gives (x : InputSectionId × List (FrameMixed.Part K)) (p : InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K) : Prop :=
  p.1 = x.1 ∧ Owned [] x.2 ∧ Left (x.2.any FrameMixed.Part.gone) (x.2.flatMap FrameMixed.Part.out) (x.2.flatMap FrameMixed.Part.keys) p.2.1.val p.2.2.val

/-- All FDEs of the link that stay, in order, each with its section. -/
def all (xs : List (InputSectionId × List (FrameMixed.Part K))) : List (InputSectionId × Live K) := xs.flatMap fun x => (lives [] x.2).map (x.1,·)

theorem linked : ∀ {xs : List (InputSectionId × List (FrameMixed.Part K))} {ps : List (InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K)},
    List.Forall₂ Gives xs ps → ∃ its, link ps = some its ∧ List.Forall₂ (fun (x : InputSectionId × Live K) i => Has x.1 x.2 i) (all xs) (its.filter fun i => isFde i.record) ∧
      ∀ i ∈ its, ∃ x ∈ xs, From x.1 x.2 i
  | _, _, .nil => ⟨[],rfl,.nil,by simp⟩
  | _, _, .cons (a := x) (b := (s,rs,ks)) one more => by
    obtain ⟨its,run,are,from_⟩ := linked more
    obtain ⟨file,own,left⟩ := one
    simp only at file left
    subst file
    obtain ⟨mine,run',are'⟩ := listed x.1 own left
    refine ⟨mine ++ its,by simp [link,run,run'],?_,fun i m => ?_⟩
    · rw [List.filter_append]
      refine List.rel_append ?_ are
      exact List.forall₂_map_left_iff.mpr are'
    · rcases List.mem_append.mp m with m | m
      · exact ⟨x,List.mem_cons_self,picked x.1 own left run' i m⟩
      · exact (from_ i m).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩

/-- **A small link keeps every FDE that the walk leaves, and no other**, in the order of the inputs. Each comes after a CIE with the key of its own one, and
the records lie one after another. This holds for sections with any CIEs. -/
theorem serial [DecidableEq K] (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (ids : Slice InputSectionId) (parsed : alloc.vec.Vec (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : ids.val.length = parsed.val.length)
    (xs : List (InputSectionId × List (FrameMixed.Part K))) (gives : List.Forall₂ Gives xs (ids.val.zip parsed.val)) (few : FrameGather.count parsed.val < 2^32)
    (small : FrameGather.total parsed.val+4 < 2^64) :
    ∃ eh out, collect_serial eq hash ids parsed = ok (.Ok eh) ∧ FrameGather.Collected eh out ∧ FrameGather.Linked out ∧
      List.Forall₂ (fun (x : InputSectionId × Live K) i => Has x.1 x.2 i) (all xs) (FrameGather.fdes out) ∧ ∀ e ∈ out, ∃ x ∈ xs, From x.1 x.2 e.1 := by
  obtain ⟨its,run,are,from_⟩ := linked gives
  obtain ⟨eh,out,made,good,whole⟩ := FrameGather.collected eq hash same ids parsed long its run few small
  exact ⟨eh,out,made,good,whole.linked,by rw [whole.fdes]; exact are,fun e m => from_ e.1 ((whole.from_ e m).resolve_left (by simp))⟩

/-- Each CIE that the walk leaves has its key. -/
theorem rowed (live : Nat → Bool) : ∀ (ps : List (FrameMixed.Part K)) (met : List (Std.U32 × CachedCie × K)) (rs' : List Rec) (n : Nat),
    Owned met ps → Picks live (ps.flatMap FrameMixed.Part.out) rs' →
    (FrameShare.rows n rs').length = (FrameCies.survivors live met.length (ps.flatMap FrameMixed.Part.keys)).length
  | [], _, _, _, _, picks => by cases picks; rfl
  | .cie a b c k :: ps, met, rs', n, own, picks => by
    obtain ⟨number,_,own⟩ := own
    have no : isFde (FrameParse.record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)) = false := by
      unfold FrameParse.record isFde; cases c.relative <;> rfl
    have num : (FrameParse.record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)).payload.val = met.length := number
    have ih (rs' : List Rec) (n : Nat) (picks : Picks live (ps.flatMap FrameMixed.Part.out) rs') := rowed live ps (met ++ [(UScalar.cast .U32 a,c,k)]) rs' n own picks
    simp only [List.length_append,List.length_singleton] at ih
    simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,List.singleton_append,FrameCies.survivors] at picks ⊢
    cases picks with
    | drop _ dead picks =>
      rw [num] at dead
      simpa [dead] using ih _ n picks
    | @keep _ r' _ _ yes same _ picks =>
      rw [num] at yes
      have cie : isFde r' = false := by rw [← no]; unfold isFde; rw [same.2.2.2]
      simpa [yes,FrameShare.rows,cie] using ih _ n picks
  | .fde a b o c stays :: ps, met, rs', n, own, picks => by
    cases stays with
    | false => simpa [FrameMixed.Part.keys] using rowed live ps met rs' n own.2 (by simpa [FrameMixed.Part.out] using picks)
    | true =>
      simp only [List.flatMap_cons,FrameMixed.Part.out,FrameMixed.Part.keys,ite_true,List.singleton_append,List.nil_append] at picks ⊢
      cases picks with
      | drop no _ _ => simp [FrameParse.record,isFde] at no
      | @keep _ r' _ rs' yes same number picks =>
        have fde : isFde r' = true := by unfold isFde; rw [same.2.2.2]; rfl
        simpa [FrameShare.rows,fde] using rowed live ps met rs' (n+1) own.2 picks

theorem keyed {ps : List (FrameMixed.Part K)} {rs : List Rec} {ks : List K} (own : Owned [] ps)
    (left : Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) rs ks) :
    (FrameShare.rows 0 rs).length = ks.length := by
  unfold Left at left
  split at left
  · obtain ⟨rfl,rfl⟩ := left; rfl
  · obtain ⟨live,picks,rfl⟩ := left
    exact rowed live ps [] rs 0 own picks

theorem items_length (s : InputSectionId) : ∀ (rs : List Rec) (met ks : List K) its, items s met rs ks = some its → its.length = rs.length
  | [], _, _, _, h => by cases h; rfl
  | r :: rs, met, ks, its, h => by
    unfold items at h
    split at h
    · split at h
      · obtain ⟨more,run,rfl⟩ := Option.map_eq_some_iff.mp h
        simp [items_length s rs _ _ _ run]
      · cases h
    · split at h
      · obtain ⟨more,run,rfl⟩ := Option.map_eq_some_iff.mp h
        simp [items_length s rs _ _ _ run]
      · cases h

theorem lives_length : ∀ (ps : List (FrameMixed.Part K)) (met : List (Std.U32 × CachedCie × K)), Owned met ps → (lives met ps).length = (ps.map FrameMixed.Part.seen).sum
  | [], _, _ => rfl
  | .cie a b c k :: ps, met, own => by simpa [lives,FrameMixed.Part.seen] using lives_length ps _ own.2.2
  | .fde a b o c stays :: ps, met, own => by
    obtain ⟨⟨k,here⟩,own⟩ := own
    cases stays <;> simp [lives,here,FrameMixed.Part.seen,lives_length ps met own]; omega

/-- The FDEs that the observer saw are among the records. -/
theorem seen_few (s : InputSectionId) {ps : List (FrameMixed.Part K)} {rs : List Rec} {ks : List K} (own : Owned [] ps)
    (left : Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) rs ks) :
    (ps.map FrameMixed.Part.seen).sum ≤ rs.length := by
  obtain ⟨its,run,all⟩ := listed s own left
  rw [← lives_length ps [] own,all.length_eq,← items_length s rs [] ks its run]
  exact List.length_filter_le ..

theorem all_keyed : ∀ {xs : List (InputSectionId × List (FrameMixed.Part K))} {ss : List InputSectionId} {ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)}, ss.length = ps.length →
    List.Forall₂ Gives xs (ss.zip ps) → ∀ p ∈ ps, (FrameShare.rows 0 p.1.val).length = p.2.val.length := by
  intro xs ss ps long gives p m
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
  have here : i < (ss.zip ps).length := by simp [long,lt]
  obtain ⟨_,own,left⟩ := (List.forall₂_iff_get.mp gives).2 i (by rw [gives.length_eq]; exact here) here
  simp only [List.get_eq_getElem,List.getElem_zip] at left
  exact keyed own left

/-- **So does a large link**, whatever its workers do. -/
theorem parallel [DecidableEq K] (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (par : bald_par.Par)
    (ids : Slice InputSectionId) (parsed : Slice (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : ids.val.length = parsed.val.length)
    (xs : List (InputSectionId × List (FrameMixed.Part K))) (gives : List.Forall₂ Gives xs (ids.val.zip parsed.val)) (few : FrameGather.count parsed.val < 2^32)
    (small : FrameGather.total parsed.val+4 < 2^64) (room : parsed.val.length < Std.Usize.max) :
    ∃ eh out, bald_eh_frame_collect.parallel.collect_parallel eq hash par ids parsed = ok (.Ok eh) ∧ FrameGather.Collected eh out ∧ FrameGather.Linked out ∧
      List.Forall₂ (fun (x : InputSectionId × Live K) i => Has x.1 x.2 i) (all xs) (FrameGather.fdes out) ∧ ∀ e ∈ out, ∃ x ∈ xs, From x.1 x.2 e.1 := by
  obtain ⟨its,run,are,from_⟩ := linked gives
  obtain ⟨eh,out,made,good,whole⟩ := FrameParallel.gathered eq hash same par ids parsed long its run (all_keyed long gives) few small room
  exact ⟨eh,out,made,good,whole.linked,by rw [whole.fdes]; exact are,fun e m => from_ e.1 ((whole.from_ e m).resolve_left (by simp))⟩

#print axioms listed
#print axioms picked
#print axioms parallel
#print axioms serial
end FrameMany

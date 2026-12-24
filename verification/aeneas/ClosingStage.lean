import EdgeStage
import RankFits

/-! What the proof about `_end` and `etext` needs of the order of the sections (`EdgeStage.Closing`), from the ranks that the
sections get in GNU mode without a script. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order bald_layout_merge_types
namespace ClosingStage
open LoadStage RelroOrder
variable {σ : Type} [Foreign σ]

/-- The place of a section in the sort. -/
noncomputable def spot (s : Step.Section) : Nat := place (OrderStage.sorted s)

/-- The sections of an ordinary link in their final order. -/
structure Sections (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits)
    (ss : List Step.Section) : Prop where
  usual : Usual ss
  /-- What RELRO protects is sorted no later than `.got.plt`. -/
  near : ∀ s ∈ ss, (rules.relro && (T s).relro) = true → spot s ≤ 140
  sorted : ss.Pairwise fun s t => s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 → spot s ≤ spot t
  /-- Sections that a program can write come after the other loaded ones. -/
  last : ss.Pairwise fun s t => s.flags &&& 1#u64 ≠ 0#u64 → loaded t → t.flags &&& 1#u64 ≠ 0#u64
  /-- What RELRO protects is loaded and writable. -/
  guarded : ∀ s ∈ ss, (rules.relro && (T s).relro) = true → loaded s ∧ s.flags &&& 1#u64 ≠ 0#u64
  /-- Only `.tbss` has no memory of its own. -/
  filled : ∀ s ∈ ss, loaded s → s.size.val = 0 → LoadPlace.overlay s = true
  /-- Data that the file stores follows `.tbss`, and all other zero-filled sections follow that data. -/
  followed : ∀ s ∈ ss, loaded s → LoadPlace.overlay s = true → ∃ u ∈ ss, loaded u ∧ u.flags &&& 1#u64 ≠ 0#u64 ∧ spot s < spot u ∧
    ∀ t ∈ ss, loaded t → LoadPlace.zero t = true → LoadPlace.overlay t = false → t.flags &&& 1#u64 ≠ 0#u64 → spot u < spot t
  /-- There is only one `.tbss`. -/
  once : ss.Pairwise fun s t => LoadPlace.overlay s = true → LoadPlace.overlay t = false
  /-- RELRO does not protect everything that a program can write. -/
  spare : (∃ s ∈ ss, (rules.relro && (T s).relro) = true) → ∃ v ∈ ss, loaded v ∧ v.flags &&& 1#u64 ≠ 0#u64 ∧ 140 < spot v ∧
    LoadPlace.overlay v = false ∧ 0 < v.size.val

/-- What placement keeps of each section. -/
def Keeps (ss ss' : List Step.Section) : Prop := ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' →
  s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val

private theorem pair {α : Type} {R : α → α → Prop} {l : List α} (p : l.Pairwise R) {i j : Nat} {a b : α} (lt : i < j)
    (ha : l[i]? = some a) (hb : l[j]? = some b) : R a b := by
  obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.pairwise_iff_getElem.mp p i j x y lt

private theorem plain {f : Std.U64} (w : f &&& 1#u64 ≠ 0#u64) (x : f &&& 4#u64 = 0#u64) : BaldStage.access f.val = 6 := by
  have a := RankFits.bits f.val
  have w : f.val.testBit 0 = true := by
    by_contra no
    refine w (UScalar.eq_of_val_eq ?_)
    rw [UScalar.val_and]
    exact a.1.trans (ite_eq_right no)
  have x : f.val.testBit 2 = false := by
    by_contra no
    have y := congrArg UScalar.val x
    rw [UScalar.val_and] at y
    have y : f.val &&& 4 = 0 := y
    rw [a.2.2.1] at y; simp [no] at y
  unfold BaldStage.access
  rw [a.1,a.2.2.1,w,x]; rfl

theorem closing {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    {ss ss' : List Step.Section} (o : Sections rules T ss) (keeps : Keeps ss ss') : EdgeStage.Closing rules T ss ss' := by
  have back {k : Nat} {s' : Step.Section} (f : ss'[k]? = some s') : ∃ s, ss[k]? = some s ∧ s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧
      s.size.val ≤ s'.size.val := by
    have lt : k < ss.length := by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp f).1
    exact ⟨_,List.getElem?_eq_getElem lt,keeps.2 k _ s' (List.getElem?_eq_getElem lt) f⟩
  have forth {k : Nat} {s : Step.Section} (f : ss[k]? = some s) : ∃ s', ss'[k]? = some s' ∧ s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧
      s.size.val ≤ s'.size.val := by
    have lt : k < ss'.length := by rw [keeps.1]; exact (List.getElem?_eq_some_iff.mp f).1
    exact ⟨_,List.getElem?_eq_getElem lt,keeps.2 k s _ f (List.getElem?_eq_getElem lt)⟩
  have mem_ {s s' : Step.Section} (e : s'.flags = s.flags) : loaded s' ↔ loaded s := by
    unfold loaded SectionLoads.allocated grouped; simp only [e]
  have over_ {s s' : Step.Section} (e : s'.flags = s.flags) (z : s'.sh_type = s.sh_type) : LoadPlace.overlay s' = LoadPlace.overlay s := by
    unfold LoadPlace.overlay LoadPlace.zero; rw [e,z]
  have wrote (s : Step.Section) (w : s.flags &&& 1#u64 ≠ 0#u64) : SectionLoads.writable (grouped s) = true := by
    unfold SectionLoads.writable; exact bne_iff_ne.mpr w
  have lives {s s' : Step.Section} (e : s'.flags = s.flags) (z : s'.sh_type = s.sh_type) (l : loaded s) (no : LoadPlace.overlay s = false)
      (n : 0 < s'.size.val) : Lives (staged s') := by
    refine ⟨(allocated_bit s').mp ((mem_ e).mpr l),fun h => ?_,n⟩
    rw [← over_ e z] at no
    have t : s'.flags.val.testBit 10 = true := h.1
    have y : s'.sh_type = 8#u32 := UScalar.eq_of_val_eq h.2
    simp [LoadPlace.overlay,LoadPlace.zero,t,y] at no
  constructor
  · intro k s' f' l'
    obtain ⟨s,f,e,z,le⟩ := back f'
    have m := List.mem_of_getElem? f
    have l := (mem_ e).mp l'
    cases h : LoadPlace.overlay s with
    | false =>
      refine .inl (lives e z l h ?_)
      by_contra no
      have := o.filled s m l (by omega)
      rw [h] at this; cases this
    | true =>
      obtain ⟨u,mu,lu,wu,lt,first⟩ := o.followed s m l h
      obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp mu
      have zs : LoadPlace.zero s = true := by unfold LoadPlace.overlay at h; exact (Bool.and_eq_true _ _ ▸ h).2
      have ws : s.flags &&& 1#u64 ≠ 0#u64 := bne_iff_ne.mp (o.usual.zeros s m l zs)
      have after : k < j := by
        rcases Nat.lt_trichotomy k j with x|x|x
        · exact x
        · subst x; rw [f] at g; cases g; omega
        · have := pair o.sorted x g f wu ws; omega
      have short : k + 1 < ss.length := by have := (List.getElem?_eq_some_iff.mp g).1; omega
      obtain ⟨t,q⟩ : ∃ t, ss[k + 1]? = some t := ⟨_,List.getElem?_eq_getElem short⟩
      have mt := List.mem_of_getElem? q
      have lt_ : loaded t ∧ (t.flags &&& 1#u64 ≠ 0#u64 → spot t ≤ spot u) := by
        rcases Nat.lt_or_ge (k + 1) j with x|x
        · exact ⟨o.usual.front _ _ t u x q g lu,fun w => pair o.sorted x q g w wu⟩
        · obtain rfl : j = k + 1 := by omega
          rw [q] at g; cases g; exact ⟨lu,fun _ => le_rfl⟩
      have wt := pair o.last (Nat.lt_succ_self k) f q ws lt_.1
      have ot := pair o.once (Nat.lt_succ_self k) f q h
      have stored : LoadPlace.zero t = false := by
        by_contra no
        have := first t mt lt_.1 (by simpa using no) ot wt
        have := lt_.2 wt
        omega
      obtain ⟨t',q',et,zt,-⟩ := forth q
      refine .inr ⟨?_,t',q',(mem_ et).mpr lt_.1,fun y => ?_,?_⟩
      · have t10 : s'.flags &&& 1024#u64 ≠ 0#u64 := by
          unfold LoadPlace.overlay at h
          have b := (Bool.and_eq_true _ _ ▸ h).1
          intro no
          have y := congrArg UScalar.val no
          rw [UScalar.val_and,e] at y
          have y : s.flags.val &&& 1024 = 0 := y
          rw [(RankFits.bits s.flags.val).2.2.2.1,b] at y; cases y
        unfold SectionLoads.zeroTail SectionLoads.threadLocal grouped
        simp [t10]
      · have : t.sh_type = 8#u32 := by rw [← zt]; exact UScalar.eq_of_val_eq y
        simp [LoadPlace.zero,this] at stored
      · rw [et,e,plain wt (o.usual.split t mt lt_.1 (wrote t wt)),plain ws (o.usual.split s m l (wrote s ws))]
  · intro k s s' f f' g
    obtain ⟨e,z,-⟩ := keeps.2 k s s' f f'
    have m := List.mem_of_getElem? f
    obtain ⟨l,w⟩ := o.guarded s m g
    refine ⟨fun c => c ((congrArg (· &&& 4#u64) e).trans (o.usual.split s m l (wrote s w))),?_⟩
    obtain ⟨v,mv,lv,wv,far,no,n⟩ := o.spare ⟨s,m,g⟩
    obtain ⟨j,q⟩ := List.mem_iff_getElem?.mp mv
    have near : spot s ≤ 140 := o.near s m g
    obtain ⟨v',q',ev,zv,le⟩ := forth q
    refine ⟨j,v',?_,q',lives ev zv lv no (by omega)⟩
    rcases Nat.lt_trichotomy k j with x|x|x
    · exact x
    · subst x; rw [f] at q; cases q; omega
    · have := pair o.sorted x q f wv w; omega

#print axioms closing

/-! # From the sections before the sort -/

/-- The place that a section will have in the sort. -/
noncomputable def mark (now : Bool) (s : Step.Section) : Nat := by
  classical exact if orphan (OrderStage.sorted s) then 160 else RankFits.ranking now s * 4

/-- What an ordinary link has besides `DefaultOrder.Inputs`. The assumptions are about its sections, not about their order. -/
structure Stocked (now : Bool) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (outs : List Step.Section) : Prop where
  /-- Only `.tbss` has no memory of its own. -/
  filled : ∀ s ∈ outs, loaded s → s.size.val = 0 → LoadPlace.overlay s = true
  /-- There is data in the file, such as `.init_array`, that belongs after `.tbss` and before all other zero-filled sections. -/
  followed : ∀ s ∈ outs, loaded s → LoadPlace.overlay s = true → ∃ u ∈ outs, loaded u ∧ u.flags &&& 1#u64 ≠ 0#u64 ∧ mark now s < mark now u ∧
    ∀ t ∈ outs, loaded t → LoadPlace.zero t = true → LoadPlace.overlay t = false → t.flags &&& 1#u64 ≠ 0#u64 → mark now u < mark now t
  /-- There is only one `.tbss`. -/
  once : ∀ (i j : Nat) s t, i ≠ j → outs[i]? = some s → outs[j]? = some t → LoadPlace.overlay s = true → LoadPlace.overlay t = false
  /-- RELRO does not protect everything that a program can write. -/
  spare : (∃ s ∈ outs, ∃ r a, (T { s with rank := r, align := a }).relro = true) → ∃ v ∈ outs, loaded v ∧ v.flags &&& 1#u64 ≠ 0#u64 ∧
    140 < mark now v ∧ LoadPlace.overlay v = false ∧ 0 < v.size.val

/-- What the ranks, the new alignments and the order change. -/
structure Moved (now : Bool) (outs ss : List Step.Section) (from_ : Nat → Nat) : Prop where
  back : ∀ (k : Nat) s, ss[k]? = some s → ∃ t, outs[from_ k]? = some t ∧ s = { t with rank := s.rank, align := s.align } ∧
    s.rank.val = RankFits.ranking now t
  forth : ∀ t ∈ outs, ∃ s ∈ ss, s = { t with rank := s.rank, align := s.align } ∧ s.rank.val = RankFits.ranking now t
  apart : ∀ i j, i < ss.length → j < ss.length → from_ i = from_ j → i = j

private theorem marks {now : Bool} {s t : Step.Section} (e : s = { t with rank := s.rank, align := s.align })
    (r : s.rank.val = RankFits.ranking now t) : spot s = mark now t := by
  have same : orphan (OrderStage.sorted s) ↔ orphan (OrderStage.sorted t) := by rw [e]; exact Iff.rfl
  unfold spot place mark
  have r : (OrderStage.sorted s).rank.val = RankFits.ranking now t := r
  by_cases o : orphan (OrderStage.sorted t)
  · rw [ite_eq_left (same.mpr o),ite_eq_left o]
  · rw [ite_eq_right fun h => o (same.mp h),ite_eq_right o,r]

theorem sections {now : Bool} {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    {outs ss : List Step.Section} {from_ : Nat → Nat} (m : Moved now outs ss from_) (o : Stocked now T outs) (usual : Usual ss)
    (near : ∀ s ∈ ss, (rules.relro && (T s).relro) = true → spot s ≤ 140)
    (sorted : ss.Pairwise fun s t => s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 → spot s ≤ spot t)
    (last : ss.Pairwise fun s t => s.flags &&& 1#u64 ≠ 0#u64 → loaded t → t.flags &&& 1#u64 ≠ 0#u64)
    (guarded : ∀ s ∈ ss, (rules.relro && (T s).relro) = true → loaded s ∧ s.flags &&& 1#u64 ≠ 0#u64) : Sections rules T ss := by
  have old {s : Step.Section} (h : s ∈ ss) : ∃ t ∈ outs, s = { t with rank := s.rank, align := s.align } ∧ spot s = mark now t := by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨t,g,e,r⟩ := m.back k s f
    exact ⟨t,List.mem_of_getElem? g,e,marks e r⟩
  have new {t : Step.Section} (h : t ∈ outs) : ∃ s ∈ ss, s = { t with rank := s.rank, align := s.align } ∧ spot s = mark now t := by
    obtain ⟨s,ms,e,r⟩ := m.forth t h
    exact ⟨s,ms,e,marks e r⟩
  refine ⟨usual,near,sorted,last,guarded,fun s h l z => ?_,fun s h l z => ?_,?_,fun ⟨s,h,g⟩ => ?_⟩
  · obtain ⟨t,mt,e,-⟩ := old h
    rw [e] at l z ⊢; exact o.filled t mt l z
  · obtain ⟨t,mt,e,k⟩ := old h
    rw [e] at l z
    obtain ⟨u,mu,lu,wu,lt,first⟩ := o.followed t mt l z
    obtain ⟨v,mv,ev,kv⟩ := new mu
    refine ⟨v,mv,by rw [ev]; exact lu,by rw [ev]; exact wu,by rw [k,kv]; exact lt,fun x mx lx zx nx wx => ?_⟩
    obtain ⟨y,my,ey,ky⟩ := old mx
    rw [ey] at lx zx nx wx
    rw [kv,ky]; exact first y my lx zx nx wx
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt a
    obtain ⟨s,f,e,-⟩ := m.back i _ (List.getElem?_eq_getElem hi)
    obtain ⟨t,g,e',-⟩ := m.back j _ (List.getElem?_eq_getElem hj)
    rw [e] at a; rw [e']
    exact o.once _ _ s t (fun h => by have := m.apart i j hi hj h; omega) f g a
  · obtain ⟨t,mt,e,-⟩ := old h
    have g : (T s).relro = true := ((Bool.and_eq_true _ _).mp g).2
    obtain ⟨v,mv,lv,wv,far,no,n⟩ := o.spare ⟨t,mt,s.rank,s.align,by rw [← e]; exact g⟩
    obtain ⟨w,mw,ew,kw⟩ := new mv
    exact ⟨w,mw,by rw [ew]; exact lv,by rw [ew]; exact wv,by rw [kw]; exact far,by rw [ew]; exact no,by rw [ew]; exact n⟩

#print axioms sections
end ClosingStage

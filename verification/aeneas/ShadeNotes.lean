import ScanHides
import ScanSeat

/-! What Bald writes down about the files in a group with archives before the scan: `DsoShadows::grouped` goes through the first file and the first
object of each name that has some behind its first archive, and `note_group_shadow` keeps the ones that stand in a group. This gives `Shades`. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open bald_resolve_extract_pipeline.bald_resolve_extract_shadows (DsoShadows)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (ScanOrder)
open LinkResolve (Object Shelf Place Provides Lazy Early)
open core.iter.traits.iterator
namespace ShadeNotes
open DrainRun (Archives Seated wide)
open ProviderPick (label)
open GroupShadow (Shaded definer)
open ScanLate (Shades Lies First)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]
private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The number that is written down for a name, and the greatest number if there is none. -/
def least (G : Shaded) (k : Nat) (l : Bool) : Nat := ((definer G k l).map (·.val)).getD Usize.max

theorem least_real {G : Shaded} {k l} {i : Std.Usize} (h : definer G k l = some i) : least G k l = i.val := by simp [least,h]
theorem real_least {G : Shaded} {k l} (h : least G k l < Usize.max) : ∃ i, definer G k l = some i ∧ i.val = least G k l := by
  unfold least at *
  cases e : definer G k l with
  | none => rw [e] at h; simp at h
  | some i => exact ⟨i,rfl,by simp⟩

/-- An entry that is missing reads like the greatest number. -/
private theorem lane_none (o : Option (Std.Array Std.Usize 2#usize)) (l : Bool) : ((o.bind fun p => p.val[if l then 1 else 0]?).map (·.val)).getD Usize.max =
    (((o.getD (Array.repeat 2#usize core.num.Usize.MAX)).val[if l then 1 else 0]?).map (·.val)).getD Usize.max := by
  cases o with
  | some p => rfl
  | none => cases l <;> simp [core.num.Usize.MAX,Usize.max_def]

/-- One call writes down the smaller number, for one name and one of its two entries. -/
theorem one_noted (c : Chosen (σ := σ)) (key input : Std.Usize) (regular : Bool) : ∃ G', Chosen.note_group_shadow c key input regular = ok { c with group_shadows := G' } ∧
    ∀ k l, least G' k l = if k = key.val ∧ l = regular then min (least c.group_shadows k l) input.val else least c.group_shadows k l := by
  let a : Std.Array Std.Usize 2#usize := Array.repeat 2#usize core.num.Usize.MAX
  obtain ⟨e,put,entry,insert,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize c.group_shadows key a
    (fun x => rfl)
  let old : Std.Array Std.Usize 2#usize := ((c.group_shadows.entries.find? fun e => decide (key = e.1)).map Prod.snd).getD a
  let n : Std.Usize := if regular then 1#usize else 0#usize
  have small : n.val < old.length := by cases regular <;> simp [n]
  obtain ⟨⟨z,back⟩,index,ez,eback⟩ := Straight.result (Array.index_mut_usize_spec old n small)
  have cast : core.convert.num.FromUsizeBool.from regular = n := by cases regular <;> rfl
  refine ⟨⟨(put (back (core.cmp.impls.OrdUsize.min z input))).entries⟩,?_,fun k l => ?_⟩
  · unfold Chosen.note_group_shadow
    refine (Straight.pass entry _).trans ?_
    dsimp only
    refine (Straight.pass insert _).trans ?_
    dsimp only
    refine (Straight.pass (congrArg ok cast) _).trans ?_
    refine (Straight.pass index _).trans ?_
    simp only [uncurry, lift, bind_ok]
  have at_ (G : Shaded) (u : Std.Usize) : (G.entries.find? fun e => decide (u.val = e.1.val)) = G.entries.find? fun e => decide (u = e.1) :=
    congrArg (List.find? · G.entries) (funext fun e => decide_eq_decide.mpr (UScalar.eq_equiv u e.1).symm)
  by_cases big : ∃ u : Std.Usize, u.val = k
  swap
  · have none_ (G : Shaded) : least G k l = Usize.max := by
      have : (G.entries.find? fun e => decide (k = e.1.val)) = none := List.find?_eq_none.mpr fun e _ => by simpa using fun h => big ⟨e.1,h.symm⟩
      simp [least,definer,this]
    rw [none_,none_,ite_eq_right fun h => big ⟨key,h.1.symm⟩]
  obtain ⟨u,rfl⟩ := big
  have now := after (back (core.cmp.impls.OrdUsize.min z input)) u
  have same : u.val = key.val ↔ u = key := (UScalar.eq_equiv u key).symm
  unfold least definer
  rw [at_,at_,now]
  by_cases h : u = key
  swap
  · rw [ite_eq_right h]; exact (ite_eq_right fun x => h (same.mp x.1)).symm
  subst h
  rw [ite_eq_left rfl,eback]
  have few : (core.cmp.impls.OrdUsize.min z input).val = min z.val input.val := by simp
  have was := lane_none ((c.group_shadows.entries.find? fun e => decide (u = e.1)).map Prod.snd) l
  rw [was]
  change (((old.set n (core.cmp.impls.OrdUsize.min z input)).val[if l then 1 else 0]?).map (·.val)).getD Usize.max = _
  have len : old.val.length = 2 := by simp
  have at_n : old.val[n.val]? = some z := by rw [ez]; exact List.getElem?_eq_getElem _
  rw [Array.set_val_eq,List.getElem?_set]
  have n_is : n.val = if regular then 1 else 0 := by cases regular <;> rfl
  change _ = if u.val = u.val ∧ l = regular then min (((old.val[if l then 1 else 0]?).map (·.val)).getD Usize.max) input.val else ((old.val[if l then 1 else 0]?).map (·.val)).getD Usize.max
  by_cases h : l = regular
  · subst h
    rw [ite_eq_left n_is]
    refine Eq.trans ?_ (ite_eq_left ⟨rfl,rfl⟩).symm
    rw [← n_is,at_n,ite_eq_left (by omega)]
    simp [few]
  · have : n.val ≠ if l then 1 else 0 := by rw [n_is]; cases l <;> cases regular <;> simp_all
    rw [ite_eq_right this]
    exact (ite_eq_right fun x => h x.2).symm

/-- The calls one after the other. -/
def notes (c : Chosen (σ := σ)) (L : List (Std.Usize × Std.Usize × Bool)) : Result (Chosen (σ := σ)) := L.foldlM (fun c x => c.note_group_shadow x.1 x.2.1 x.2.2) c

theorem notes_exact : ∀ (L : List (Std.Usize × Std.Usize × Bool)) (c : Chosen (σ := σ)), ∃ G', notes c L = ok { c with group_shadows := G' } ∧
    ∀ k l, least G' k l ≤ least c.group_shadows k l ∧ (∀ x ∈ L, x.1.val = k → x.2.2 = l → least G' k l ≤ x.2.1.val) ∧
      (least G' k l = least c.group_shadows k l ∨ ∃ x ∈ L, x.1.val = k ∧ x.2.2 = l ∧ least G' k l = x.2.1.val)
  | [], c => ⟨c.group_shadows,rfl,fun k l => ⟨Nat.le_refl _,nofun,.inl rfl⟩⟩
  | x :: L, c => by
    obtain ⟨G,one,is⟩ := one_noted c x.1 x.2.1 x.2.2
    obtain ⟨G',rest,all⟩ := notes_exact L { c with group_shadows := G }
    refine ⟨G',?_,fun k l => ?_⟩
    · unfold notes at rest ⊢
      rw [List.foldlM_cons]
      exact (Straight.pass one _).trans rest
    obtain ⟨le,each,which⟩ := all k l
    have is := is k l
    dsimp only at le which
    have low : least G k l ≤ least c.group_shadows k l := by rw [is]; split <;> omega
    refine ⟨Nat.le_trans le low,fun y my hk hl => ?_,?_⟩
    · rcases List.mem_cons.mp my with rfl | my
      · rw [ite_eq_left ⟨hk.symm,hl.symm⟩] at is; omega
      · exact each y my hk hl
    · rcases which with same | ⟨y,my,h⟩
      · by_cases h : k = x.1.val ∧ l = x.2.2
        · rw [ite_eq_left h] at is
          rcases Nat.le_total (least c.group_shadows k l) x.2.1.val with le' | le'
          · exact .inl (by omega)
          · exact .inr ⟨x,by simp,h.1.symm,h.2.symm,by omega⟩
        · rw [ite_eq_right h] at is
          exact .inl (by omega)
      · exact .inr ⟨y,List.mem_cons_of_mem _ my,h⟩

/-- The walk that `grouped` returns. -/
abbrev walk := IteratorFilter (IteratorChain
    (IteratorMap (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV Std.Usize Std.Usize)
      DsoShadows.grouped.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool)
    (IteratorMap (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV Std.Usize Std.Usize)
      DsoShadows.grouped.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool))
  DsoShadows.grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3TupleUsizeUsizeBoolBool

private theorem entries_yield (l : List (Std.Usize × Std.Usize)) :
    (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV Std.Usize Std.Usize).Yields l l := by
  induction l with
  | nil => exact .nil (t := []) rfl
  | cons x l ih => exact .cons (t := l) rfl ih

/-- Which files `grouped` lists: the first file (`false`) and the first object (`true`) of each name that the table has, if they stand in a group. -/
theorem grouped_yields (d : DsoShadows) (o : ScanOrder) (rows : ScanGrouped.Rows o)
    (within : ∀ x, x ∈ d.first.entries ∨ x ∈ d.regular.entries → x.2.val < o.rank.val.length) : ∃ it L, DsoShadows.grouped d o = ok it ∧ walk.Yields it L ∧
    ∀ k i l, (k,i,l) ∈ L ↔ (k,i) ∈ (if l then d.regular else d.first).entries ∧ (ScanGrouped.Told o i.val ∨ ∃ j, ScanGrouped.Partner o i.val j) := by
  classical
  have one := (entries_yield (core.slice.Slice.ties d.first.entries).val).map
    DsoShadows.grouped.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool () (fun x => (x.1,x.2,false)) (fun _ _ => rfl)
  have two := (entries_yield (core.slice.Slice.ties d.regular.entries).val).map
    DsoShadows.grouped.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool () (fun x => (x.1,x.2,true)) (fun _ _ => rfl)
  have m1 x : x ∈ (core.slice.Slice.ties d.first.entries).val ↔ x ∈ d.first.entries := (core.slice.Slice.ties d.first.entries).property.mem_iff
  have m2 x : x ∈ (core.slice.Slice.ties d.regular.entries).val ↔ x ∈ d.regular.entries := (core.slice.Slice.ties d.regular.entries).property.mem_iff
  have all := (one.chain two).filter DsoShadows.grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3TupleUsizeUsizeBoolBool o
    (fun x => decide (ScanGrouped.Told o x.2.1.val ∨ ∃ j, ScanGrouped.Partner o x.2.1.val j)) fun x mem => by
      have lt : x.2.1.val < o.rank.val.length := by
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
          exact within y (.inl ((m1 y).mp my))
        · obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
          exact within y (.inr ((m2 y).mp my))
      obtain ⟨b,run,is⟩ := ScanGrouped.grouped_exact _ rows x.2.1 lt
      obtain rfl : b = decide (ScanGrouped.Told o x.2.1.val ∨ ∃ j, ScanGrouped.Partner o x.2.1.val j) := by
        rw [Bool.eq_iff_iff,is,decide_eq_true_eq]
      exact (Straight.pass (run) _).trans rfl
  have run : DsoShadows.grouped d o = ok ⟨⟨some ⟨(core.slice.Slice.ties d.first.entries).val,()⟩,⟨(core.slice.Slice.ties d.regular.entries).val,()⟩⟩,o⟩ := by
    unfold DsoShadows.grouped
    simp [std.collections.hash.map.HashMap.iter,Iterator.map.default,Iterator.chain.default,Iterator.filter.default]
  refine ⟨_,_,run,all,fun k i l => ?_⟩
  rw [List.mem_filter,List.mem_append,List.mem_map,List.mem_map,decide_eq_true_eq]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro (⟨y,my,e⟩ | ⟨y,my,e⟩) <;> cases e
    · exact (m1 _).mp my
    · exact (m2 _).mp my
  · intro h
    cases l with
    | false => exact .inl ⟨_,(m1 (k,i)).mpr h,rfl⟩
    | true => exact .inr ⟨_,(m2 (k,i)).mpr h,rfl⟩

/-- What the map has for a name. -/
def held (m : std.collections.hash.map.HashMap Std.Usize Std.Usize) (k : Nat) : Option Std.Usize := (m.entries.find? fun e => decide (k = e.1.val)).map Prod.snd

theorem held_mem {m : std.collections.hash.map.HashMap Std.Usize Std.Usize} {k : Nat} {i : Std.Usize} (h : held m k = some i) : ∃ u, u.val = k ∧ (u,i) ∈ m.entries := by
  obtain ⟨⟨u,_⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u,(by simpa using List.find?_some found : k = u.val).symm,List.mem_of_find?_eq_some found⟩

/-- **What is written down before the scan is `Shades`.** The table has the first file for a name that no file has before all archives (`firsts`), and never a file without the name (`sound`). -/
theorem shades_exact {a : Archives} {start reg : List Object} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {used : Object → Prop} {d : DsoShadows}
    (lies : Lies a start reg us place pl) (seated : Seated a us place) (sub : ∀ i o, a.member i = some o → a.file i = some o) (rows : ScanGrouped.Rows a.base.order)
    (once : ∀ u i j, (u,i) ∈ d.first.entries → (u,j) ∈ d.first.entries → i = j)
    (sound : ∀ k e u i, a.entry k = some e → u.val = label e → (u,i) ∈ d.first.entries ∨ (u,i) ∈ d.regular.entries → ∃ g, a.file i.val = some g ∧ g ∈ reg ∧ g ∉ start ∧ Provides k g)
    (firsts : ∀ o d' e, used o → d' ∈ DrainRun.hard o → a.entry d'.ref.key = some e → ¬Early (wide a start reg us place) d' → First a start reg place d'.ref.key (held d.first (label e)))
    (within : ∀ x, x ∈ d.first.entries ∨ x ∈ d.regular.entries → x.2.val < a.base.order.rank.val.length)
    {c : Chosen (σ := σ)} (empty : c.group_shadows.entries = []) :
    ∃ it L G, DsoShadows.grouped d a.base.order = ok it ∧ walk.Yields it L ∧ notes c L = ok { c with group_shadows := G } ∧ Shades a start reg us place G used := by
  obtain ⟨it,L,run,yields,mem⟩ := grouped_yields d a.base.order rows within
  obtain ⟨G,noted,is⟩ := notes_exact L c
  refine ⟨it,L,G,run,yields,noted,?_⟩
  have none_ k l : least c.group_shadows k l = Usize.max := by simp [least,definer,empty]
  have which {k l} {i : Std.Usize} (h : definer G k l = some i) (real : i.val ≠ Usize.max) : ∃ u, u.val = k ∧ (u,i,l) ∈ L := by
    rcases (is k l).2.2 with h' | ⟨⟨u,j,l'⟩,mx,hk,rfl,h'⟩
    · rw [least_real h,none_] at h'; exact absurd h' real
    · rw [least_real h] at h'
      obtain rfl := UScalar.eq_of_val_eq h'
      exact ⟨u,hk,mx⟩
  constructor
  · intro k e l i he h real
    obtain ⟨u,hu,mx⟩ := which h real
    have := ((mem u i l).mp mx).1
    exact sound k e u i he hu (by cases l <;> simp_all)
  · intro o d' e g use ask he plain late mg out has
    have f := firsts o d' e use ask he late
    obtain ⟨i,g0,hi,h0,before⟩ := f.least g mg out has
    obtain ⟨g0',h0',r0,o0,p0⟩ := f.sound i hi
    cases Option.some.inj (h0.symm.trans h0')
    refine ⟨g0,r0,o0,p0,before,fun p z unit => ?_⟩
    obtain ⟨u,hu,mu⟩ := held_mem hi
    have li : i.val < _ := within (u,i) (.inl mu)
    obtain ⟨n,hn⟩ := (seated.members p).mp z
    have fn := sub _ _ hn
    have ln := lies.within _ _ fn
    have same : ScanVisits.rankOf a.base.order n = ScanVisits.rankOf a.base.order i.val := by
      have x := lies.placed.unit n i.val ln li
      have y := lies.placed.unit i.val n li ln
      rw [lies.file _ _ fn,lies.file _ _ h0] at x y
      omega
    have other : ScanVisits.startOf a.base.order n ≠ ScanVisits.startOf a.base.order i.val := by
      intro eq
      have x := lies.placed.shelf n i.val ln li same
      have y := lies.placed.shelf i.val n li ln same.symm
      rw [lies.file _ _ fn,lies.file _ _ h0] at x y
      have := lies.differ g0 r0 o0 p z unit.symm
      omega
    have mx : (u,i,false) ∈ L := (mem u i false).mpr ⟨mu,.inr ⟨n,ln,same,other⟩⟩
    have le := (is (label e) false).2.1 _ mx hu rfl
    dsimp only at le
    have small : i.val < Usize.max := by have : a.base.order.rank.val.length ≤ Usize.max := a.base.order.rank.property; omega
    obtain ⟨j,hj,ej⟩ := real_least (G := G) (k := label e) (l := false) (by omega)
    obtain ⟨u',hu',mx'⟩ := which hj (by omega)
    obtain rfl : u' = u := UScalar.eq_of_val_eq (hu'.trans hu.symm)
    obtain rfl := once _ _ _ ((mem u' j false).mp mx').1 mu
    exact ⟨j,hj,by omega,h0⟩
#print axioms one_noted
#print axioms grouped_yields
#print axioms shades_exact
end ShadeNotes

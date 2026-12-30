import PeWeakThin
import PartialPicks

/-! The table of a large link's first aliases, which tells the names with one alias in many files from others. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open core.iter.traits.iterator
open PartialLoop (bound)
-- One of two steps fits the build with overflow checks and the other the one without.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace PeWeakRust

/-- What a mapped iterator is collected to are the results of its calls, if those leave the closure's state alone. -/
theorem mapped {I F T U : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F} {i : I} {xs : List T} (y : it.Yields i xs)
    (still : ∀ x r, fn.call_mut f x = ok r → r.2 = f) : ∀ {acc ys : List U}, alloc.vec.FromIteratorVec.iterToList (IteratorMap it fn) ⟨i,f⟩ acc = ok ys →
      ∃ os, List.Forall₂ (fun x o => fn.call_mut f x = ok (o,f)) xs os ∧ ys = acc.reverse ++ os := by
  induction y with
  | @nil s t stop =>
    intro acc ys run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o,n⟩,step,run⟩ := bound run
    change core.iter.adapters.map.Map.next _ _ _ = _ at step
    unfold core.iter.adapters.map.Map.next at step
    obtain ⟨p,one,step⟩ := bound step
    cases ok_injective (one.symm.trans stop)
    cases ok_injective step
    cases ok_injective run
    exact ⟨[],.nil,by simp⟩
  | @cons s t x xs step _ ih =>
    intro acc ys run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o,n⟩,first,after⟩ := bound run
    change core.iter.adapters.map.Map.next _ _ _ = _ at first
    unfold core.iter.adapters.map.Map.next at first
    obtain ⟨p,one,first⟩ := bound first
    cases ok_injective (one.symm.trans step)
    obtain ⟨⟨u,f'⟩,call,first⟩ := bound first
    cases ok_injective first
    have : f' = f := still _ _ call
    subst this
    obtain ⟨os,all,rfl⟩ := ih (acc := u::acc) after
    exact ⟨u::os,.cons call all,by simp⟩

variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the table says of alias number `i`. -/
def Entry (objects : Objects (σ := σ)) (all : List Alias) (i : Nat) (a : Alias) (x : Bytes × distinct.First) : Prop :=
  all[i]? = some a ∧ x.1 = a.name ∧ x.2.at.val = i ∧ x.2.fallback = a.fallback ∧ x.2.search = a.search ∧ (x.2.same = true → Open objects a)

theorem entry_ok {objects : Objects (σ := σ)} {all : List Alias} {i : Std.Usize} {a : Alias} {x} (at_ : all[i.val]? = some a) (few : i.val < 2^32)
    (h : distinct.entry objects i a = ok x) : Entry objects all i.val a x := by
  unfold distinct.entry at h
  obtain ⟨same,asked,h⟩ := bound h
  obtain ⟨i',cast,h⟩ := bound h
  cases ok_injective cast
  cases ok_injective h
  refine ⟨at_,rfl,?_,rfl,rfl,fun w => ?_⟩
  · simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using few)
  · unfold distinct.is_public at asked
    obtain ⟨c1,h1,asked⟩ := bound asked
    obtain ⟨i1,h2,asked⟩ := bound asked
    obtain ⟨t,h3,asked⟩ := bound asked
    split at asked
    · rename_i e
      exact ⟨t,by simp [target,h1,h2,h3],e⟩
    · cases ok_injective asked; cases w

#print axioms entry_ok

/-- **What `NameMap::from_groups` has to do for `by_name`:** a name's entry is one of those given, and if it says `same`, all others of the name do and agree with it. -/
def Joins (par : bald_par.Par) : Prop := ∀ (named : Slice (alloc.vec.Vec (Bytes × distinct.First))) (t : bald_pe_names.names.NameMap (σ := σ) distinct.First),
  distinct.by_name par named = ok t → ∀ n f, bald_pe_names.names.NameMap.get distinct.First.Insts.CoreMarkerCopy t n = ok (some f) → f.same = true →
    ∃ x ∈ (named.val.map (·.val)).flatten, x.1 = n ∧ x.2.at = f.at ∧ ∀ y ∈ (named.val.map (·.val)).flatten, y.1 = n → y.2.same = true ∧ y.2.search = x.2.search ∧ y.2.fallback = x.2.fallback

/-- The aliases from `k*4096` on, as one worker gets them. -/
theorem chunk_ok {objects : Objects (σ := σ)} {k : Std.Usize} {p : Slice Alias} {v} (room : k.val * 4096 + p.val.length ≤ Std.Usize.max)
    (h : distinct.firsts.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SliceAliasVecPairShared4SliceU8First.call objects (k,p) = ok v) :
    v.val.length = p.val.length ∧ ∀ (j : Nat) a x, p.val[j]? = some a → v.val[j]? = some x → ∃ i : Std.Usize, i.val = k.val * 4096 + j ∧ distinct.entry objects i a = ok x := by
  have size : distinct.FEW.val = 4096 := by simp [distinct.FEW]
  unfold distinct.firsts.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SliceAliasVecPairShared4SliceU8First.call at h
  obtain ⟨i,iter_,h⟩ := bound h
  cases ok_injective iter_
  obtain ⟨e,enum_,h⟩ := bound h
  cases ok_injective enum_
  obtain ⟨m,maps,h⟩ := bound h
  cases ok_injective maps
  obtain ⟨xs,yields,items,places⟩ := PartialPicks.numbered p 0#usize p.val (by simp)
  obtain ⟨it,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨list,run,h⟩ := bound h
  have v_ : v.val = list := by
    split at h
    · cases ok_injective h; simp
    · simp at h
  have one : ∀ (x : Std.Usize × Alias) r, distinct.firsts.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared8AliasPairShared10SliceU8First.call_mut (objects,k) x = ok r →
      r.2 = (objects,k) ∧ (k.val * 4096 + x.1.val ≤ Std.Usize.max → ∃ i : Std.Usize, i.val = k.val * 4096 + x.1.val ∧ distinct.entry objects i x.2 = ok r.1) := by
    intro x r call
    unfold distinct.firsts.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared8AliasPairShared10SliceU8First.call_mut at call
    obtain ⟨i1,times,call⟩ := bound call
    obtain ⟨i2,plus,call⟩ := bound call
    obtain ⟨⟨s1,f⟩,made,call⟩ := bound call
    cases ok_injective call
    refine ⟨rfl,fun fits => ⟨i2,?_,made⟩⟩
    obtain ⟨z,z1,z2,z3⟩ := Straight.timesSize k distinct.FEW (by rw [size]; exact Nat.le_trans (Nat.le_add_right ..) fits)
    have : i1 = z := by first | exact ok_injective (times.symm.trans z1) | exact ok_injective (times.symm.trans (congrArg ok z2))
    subst this
    obtain ⟨w,w1,w2,w3⟩ := Straight.plusSize i1 x.1 (by rw [z3,size]; exact fits)
    have : i2 = w := by first | exact ok_injective (plus.symm.trans w1) | exact ok_injective (plus.symm.trans (congrArg ok w2))
    subst this
    rw [w3,z3,size]
  obtain ⟨os,all,made⟩ := mapped yields (fun x r call => (one x r call).1) run
  rw [List.reverse_nil,List.nil_append] at made
  subst made
  have len : xs.length = p.val.length := by rw [← items,List.length_map]
  refine ⟨by rw [v_,← all.length_eq,len],fun j a x pj vj => ?_⟩
  rw [v_] at vj
  obtain ⟨lj,gj⟩ := List.getElem?_eq_some_iff.mp vj
  have lx : j < xs.length := by rw [all.length_eq]; exact lj
  have call := (List.forall₂_iff_get.mp all).2 j lx lj
  simp only [List.get_eq_getElem,gj] at call
  have second : xs[j].2 = a := by
    have := congrArg (·[j]?) items
    simpa [lx,pj] using this
  have first : xs[j].1.val = j := by
    have := congrArg (·[j]?) places
    simpa [lx,show j < p.val.length by omega] using this
  obtain ⟨i,at_,made⟩ := (one _ _ call).2 (by omega)
  exact ⟨i,by omega,by rw [← second]; exact made⟩

#print axioms chunk_ok

/-- **`firsts`** -/
theorem firsts_ok {par : bald_par.Par} {objects : Objects (σ := σ)} {l : Slice Alias} {t} (joins : Joins (σ := σ) par) (few : l.val.length < 2^32)
    (h : distinct.firsts par objects l = ok t) : Firsts objects l.val t := by
  unfold distinct.firsts at h
  have size : distinct.FEW.val = 4096 := by simp [distinct.FEW]
  obtain ⟨c,cut,h⟩ := bound h
  cases ok_injective (cut.symm.trans (ParLaws.chunks_ok par l (by omega)))
  obtain ⟨e,enum_,h⟩ := bound h
  cases ok_injective enum_
  obtain ⟨m,maps,h⟩ := bound h
  cases ok_injective maps
  obtain ⟨named,asked,h⟩ := bound h
  have max : l.val.length ≤ Std.Usize.max := l.property
  have count := ParLaws.pieces_length distinct.FEW.val l
  obtain ⟨ys,num,items,places⟩ := ParLaws.numbered_ok (bald_par.pieces distinct.FEW.val l) 0 (by rw [count,size]; omega)
  have calls := (each_zip (ParLaws.collect_map (ParLaws.gives_enumerate (inst := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Alias)
    (ParLaws.gives_chunks par l distinct.FEW) num) _ _ asked))
  obtain ⟨len,calls⟩ := calls
  have len_ : ys.length = (bald_par.pieces distinct.FEW.val l).length := by rw [← items,List.length_map]
  -- One chunk.
  have chunk : ∀ (k : Nat) v, named.val[k]? = some v → v.val.length = min 4096 (l.val.length - k*4096) ∧
      ∀ (j : Nat) x, v.val[j]? = some x → ∃ a, Entry objects l.val (k*4096+j) a x := by
    intro k v vk
    obtain ⟨lk,gk⟩ := List.getElem?_eq_some_iff.mp vk
    have ly : k < ys.length := by omega
    have lp : k < (bald_par.pieces distinct.FEW.val l).length := by omega
    have call := calls (ys[k],v) (by rw [← gk]; exact List.mem_iff_getElem.mpr ⟨k,by simp; omega,by simp⟩)
    have first : ys[k].1.val = k := by
      have := congrArg (·[k]?) places
      simpa [ly,lp] using this
    have second : ys[k].2 = (bald_par.pieces distinct.FEW.val l)[k] := by
      have := congrArg (·[k]?) items
      simpa [ly,lp] using this
    have part : ys[k].2.val = (l.val.drop (k*4096)).take 4096 := by rw [second,ParLaws.pieces_get,size]
    have plen : ys[k].2.val.length = min 4096 (l.val.length - k*4096) := by rw [part,List.length_take,List.length_drop]
    have here : k*4096 < l.val.length := by rw [count,size] at lp; omega
    obtain ⟨vlen,each_⟩ := chunk_ok (k := ys[k].1) (p := ys[k].2) (by rw [first,plen]; omega) call
    have vlen : v.val.length = min 4096 (l.val.length - k*4096) := vlen.trans plen
    refine ⟨vlen,fun j x xj => ?_⟩
    have lj := (List.getElem?_eq_some_iff.mp xj).1
    have pj : ys[k].2.val[j]? = some (ys[k].2.val[j]'(by omega)) := List.getElem?_eq_getElem _
    obtain ⟨i,at_,made⟩ := each_ j _ x pj xj
    rw [first] at at_
    refine ⟨ys[k].2.val[j]'(by omega),?_⟩
    rw [← at_]
    refine entry_ok ?_ (by omega) made
    rw [← pj,part,at_,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
  have named_ : named.deref.val = named.val := by simp [alloc.vec.Vec.deref]
  intro n f get same_
  obtain ⟨x,mx,xn,xf,others⟩ := joins _ _ h n f get same_
  rw [named_] at mx others
  have from_ : ∀ x ∈ (named.val.map (·.val)).flatten, ∃ i a, Entry objects l.val i a x := fun x mem => by
    obtain ⟨_,mv,mx⟩ := List.mem_flatten.mp mem
    obtain ⟨v,mv',rfl⟩ := List.mem_map.mp mv
    obtain ⟨k,lk,gk⟩ := List.mem_iff_getElem.mp mv'
    obtain ⟨j,lj,gj⟩ := List.mem_iff_getElem.mp mx
    obtain ⟨a,e⟩ := (chunk k v (List.getElem?_eq_some_iff.mpr ⟨lk,gk⟩)).2 j x (List.getElem?_eq_some_iff.mpr ⟨lj,gj⟩)
    exact ⟨_,a,e⟩
  have to_ : ∀ b ∈ l.val, ∃ y ∈ (named.val.map (·.val)).flatten, ∃ i, Entry objects l.val i b y := fun b mem => by
    obtain ⟨i,li,gi⟩ := List.mem_iff_getElem.mp mem
    have lk : i/4096 < named.val.length := by rw [← len,len_,count,size]; omega
    obtain ⟨vlen,each_⟩ := chunk (i/4096) _ (List.getElem?_eq_getElem lk)
    have lj : i%4096 < (named.val[i/4096]).val.length := by rw [vlen]; omega
    obtain ⟨a,e⟩ := each_ (i%4096) _ (List.getElem?_eq_getElem lj)
    have place : i/4096*4096 + i%4096 = i := by omega
    rw [place] at e
    have : a = b := by have := e.1; rw [List.getElem?_eq_getElem li,gi] at this; exact (Option.some.inj this).symm
    subst this
    exact ⟨_,List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.getElem_mem lk),List.getElem_mem lj⟩,i,e⟩
  obtain ⟨i,a,at_,name_,place,fb,se,_⟩ := from_ x mx
  refine ⟨a,by rw [← xf,place]; exact at_,by rw [← name_]; exact xn,fun b mb bn => ?_⟩
  obtain ⟨y,my,i',_,yn,_,yf,ys_,yo⟩ := to_ b mb
  obtain ⟨o1,o2,o3⟩ := others y my (yn.trans bn)
  exact ⟨by rw [← yf,o3,fb],by rw [← ys_,o2,se],yo o1⟩

/-- **`distinct`** -/
theorem distinct_ok {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {v} (joins : Joins (σ := σ) par)
    (h : distinct.distinct par objects groups = ok v) : Thin objects (groups.val.map (·.val)).flatten v.val := by
  unfold distinct.distinct at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨count,_,h⟩ := bound h
  by_cases few : count < distinct.FEW
  · rw [ite_eq_left few] at h
    obtain ⟨ii,into,h⟩ := bound h
    cases ok_injective into
    obtain ⟨f1,one,h⟩ := bound h
    cases ok_injective one
    obtain ⟨m1,two,h⟩ := bound h
    exact all_thin (flattened groups) (fun _ => rfl) two h
  rw [ite_eq_right few] at h
  obtain ⟨all,flat_,h⟩ := bound h
  have all_ : all.val = (groups.val.map (·.val)).flatten := ParLaws.vec_val flat_
  rw [← all_]
  obtain ⟨r,small,h⟩ := bound h
  obtain ⟨b,err,h⟩ := bound h
  by_cases many : b = true
  · rw [ite_eq_left many] at h
    obtain ⟨ii,into,h⟩ := bound h
    cases ok_injective into
    obtain ⟨m1,two,h⟩ := bound h
    exact all_thin (.ofVec all) (fun _ => rfl) two h
  rw [ite_eq_right many] at h
  have small : all.val.length < 2^32 := by
    unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at small
    split at small
    · rename_i fits
      have fits : all.val.length ≤ Std.U32.max := by simpa [UScalar.inBounds] using fits
      scalar_tac
    · cases ok_injective small
      exact (many (by simpa [core.result.Result.is_err] using err.symm)).elim
  obtain ⟨t,first,h⟩ := bound h
  have eq : all.deref.val = all.slice.val := by simp [alloc.vec.Vec.deref]; rfl
  have first : Firsts objects all.slice.val t := by
    have := firsts_ok joins (by rw [eq]; exact small) first
    rwa [eq] at this
  obtain ⟨i1,iter_,h⟩ := bound h
  cases ok_injective iter_
  obtain ⟨e,enum_,h⟩ := bound h
  cases ok_injective enum_
  obtain ⟨fm,maps,h⟩ := bound h
  cases ok_injective maps
  exact par_ok (par := par) first (fun _ => rfl) rfl h
#print axioms distinct_ok

end PeWeakRust

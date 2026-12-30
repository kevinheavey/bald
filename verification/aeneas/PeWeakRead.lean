import PeWeakAll
import PartialPicks

/-! The aliases as the objects have them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open core.iter.traits.iterator core.iter.adapters
open PartialLoop (bound)
namespace PeWeakRust

section
variable {I F T U E : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T (Option (core.result.Result U E))} {f : F}

private abbrev gather (it : Iterator I T) (fn : core.ops.function.FnMut F T (Option (core.result.Result U E))) (i : filter_map.FilterMap I F) (xs : List U) : Result (List U × Option E) :=
  loop (fun ((i,xs) : filter_map.FilterMap I F × List U) => do
    let (x,i) ← (IteratorFilterMap it fn).next i
    match x with
    | none => ok (.done (xs,none))
    | some (.Ok x) => ok (.cont (i,xs ++ [x]))
    | some (.Err e) => ok (.done (xs,some e))) (i,xs)

private theorem gather_eq (i : filter_map.FilterMap I F) (xs : List U) : gather it fn i xs = ((IteratorFilterMap it fn).next i >>= fun p => match p with
    | (none,_) => ok (xs,none)
    | (some (.Ok x),i) => gather it fn i (xs ++ [x])
    | (some (.Err e),_) => ok (xs,some e)) := by
  unfold gather
  rw [loop.eq_def]
  refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
  refine congrArg (Aeneas.Std.bind ((IteratorFilterMap it fn).next i)) (funext fun r => ?_)
  obtain ⟨_ | _ | _,_⟩ := r <;> simp

/-- **What a `filter_map` that is collected without an error has given:** each call returned, and none gave an error. -/
theorem gathers {i : I} {xs : List T} (y : it.Yields i xs) (still : ∀ x r, fn.call_mut f x = ok r → r.2 = f) : ∀ {acc l : List U},
    gather it fn ⟨i,f⟩ acc = ok (l,none) → ∃ os, List.Forall₂ (fun x o => fn.call_mut f x = ok (o,f)) xs os ∧ l.map .Ok = acc.map .Ok ++ os.filterMap id := by
  induction y with
  | @nil s t stop =>
    intro acc l run
    have : (IteratorFilterMap it fn).next ⟨s,f⟩ = ok (none,⟨t,f⟩) := by
      change filter_map.FilterMap.next it fn ⟨s,f⟩ = _
      unfold filter_map.FilterMap.next
      rw [loop.eq_def]; simp [stop]
    rw [gather_eq] at run
    obtain ⟨r,one,run⟩ := bound run
    cases ok_injective (one.symm.trans this)
    cases ok_injective run
    exact ⟨[],.nil,by simp⟩
  | @cons s t x xs step _ ih =>
    intro acc l run
    have turn : (IteratorFilterMap it fn).next ⟨s,f⟩ = (do
        let (u,g) ← fn.call_mut f x
        match u with
        | none => (IteratorFilterMap it fn).next ⟨t,g⟩
        | some u => ok (some u,⟨t,g⟩)) := by
      change filter_map.FilterMap.next it fn ⟨s,f⟩ = _
      unfold filter_map.FilterMap.next
      rw [loop.eq_def]
      simp only [step,Std.bind_ok,uncurry_apply_pair]
      refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
      refine congrArg (Aeneas.Std.bind (fn.call_mut f x)) (funext fun r => ?_)
      obtain ⟨_|u,g⟩ := r
      · simp [filter_map.FilterMap.next]
      · simp
    have run' := run
    rw [gather_eq] at run'
    obtain ⟨r,one,run'⟩ := bound run'
    obtain ⟨⟨o,g⟩,call,_⟩ := bound (turn ▸ one)
    obtain rfl : g = f := still _ _ call
    rw [call] at turn
    simp only [Std.bind_ok,uncurry_apply_pair] at turn
    cases o with
    | none =>
      have : gather it fn ⟨t,g⟩ acc = ok (l,none) := by
        rw [← run,gather_eq,gather_eq ⟨s,g⟩]
        exact congrArg (Aeneas.Std.bind · _) turn.symm
      obtain ⟨os,each,is⟩ := ih this
      exact ⟨none :: os,.cons call each,by simpa using is⟩
    | some u =>
      cases ok_injective (one.symm.trans turn)
      cases u with
      | Ok u =>
        obtain ⟨os,each,is⟩ := ih run'
        exact ⟨some (.Ok u) :: os,.cons call each,by simpa using is⟩
      | Err e => cases ok_injective run'
end


variable {σ : Type} [Foreign σ] [Calls σ]

/-- `a` is what object number `oi` has in the row `index` of its symbols: a weak name with the record of its fallback, whose row is there as well. -/
def Reads (o : bald_coff.CoffObject (σ := σ)) (oi index : Std.Usize) (a : Alias) : Prop :=
  ∃ s w id i t, bald_coff_index.symbols.Symbols.at o.symbols index = ok s ∧ bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL (σ := σ) = ok w ∧ s.storage_class = w ∧
    bald_coff_types.SymbolId.from_usize_unchecked (σ := σ) index = ok id ∧ bald_coff.CoffObject.weak_external o id = ok (some (a.target,a.search)) ∧
    bald_coff_types.SymbolId.index a.target = ok i ∧ bald_coff_index.symbols.Symbols.get o.symbols i = ok (some t) ∧
    bald_coff.CoffObject.symbol_name o s = ok a.name ∧ bald_coff.CoffObject.symbol_name o t = ok a.fallback ∧ a.object = oi

/-- The row is no weak name, or its record is cut off. -/
def Skipped (o : bald_coff.CoffObject (σ := σ)) (index : Std.Usize) : Prop :=
  ∃ s w, bald_coff_index.symbols.Symbols.at o.symbols index = ok s ∧ bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL (σ := σ) = ok w ∧
    (s.storage_class ≠ w ∨ ∃ id, bald_coff_types.SymbolId.from_usize_unchecked (σ := σ) index = ok id ∧ bald_coff.CoffObject.weak_external o id = ok none)

/-- What `Alias::at` says of a row. -/
def Row (o : bald_coff.CoffObject (σ := σ)) (oi index : Std.Usize) : Option Alias → Prop
  | some a => Reads o oi index a
  | none => Skipped o index

/-- **`Alias::at`** -/
theorem at_ok {o : bald_coff.CoffObject (σ := σ)} {oi index : Std.Usize} {r} (h : Alias.at o oi index = ok (.Ok r)) :
    Row o oi index r := by
  unfold Alias.at at h
  obtain ⟨s,row,h⟩ := bound h
  obtain ⟨w,class_,h⟩ := bound h
  by_cases e : s.storage_class = w
  · rw [ite_eq_right (by simp [e])] at h
    obtain ⟨id,idx,h⟩ := bound h
    obtain ⟨x,weak,h⟩ := bound h
    cases x with
    | none => cases ok_injective h; exact ⟨s,w,row,class_,.inr ⟨id,idx,weak⟩⟩
    | some p =>
      obtain ⟨target_,search⟩ := p
      obtain ⟨i,at_,h⟩ := bound h
      obtain ⟨t,get,h⟩ := bound h
      cases t with
      | none =>
        obtain ⟨r1,ctx,h⟩ := bound h
        cases ok_injective ctx
        obtain ⟨cf,br,h⟩ := bound h
        cases ok_injective br
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | some t =>
        obtain ⟨r1,ctx,h⟩ := bound h
        cases ok_injective ctx
        obtain ⟨cf,br,h⟩ := bound h
        cases ok_injective br
        obtain ⟨n1,name1,h⟩ := bound h
        obtain ⟨n2,name2,h⟩ := bound h
        cases ok_injective h
        exact ⟨s,w,id,i,t,row,class_,e,idx,weak,at_,get,name1,name2,rfl⟩
  · rw [ite_eq_left (by simpa using e)] at h
    cases ok_injective h
    exact ⟨s,w,row,class_,.inl e⟩

#print axioms at_ok

/-- The aliases of an object: what its rows `weaks` have, in this order. -/
def Aliases (o : bald_coff.CoffObject (σ := σ)) (oi : Std.Usize) (l : List Alias) : Prop :=
  ∃ idx rs, bald_coff.CoffObject.symbol_index o = ok idx ∧ l = rs.filterMap id ∧
    List.Forall₂ (fun (w : Std.U32) r => Row o oi (UScalar.cast .Usize w) r) idx.weaks.val rs

theorem each_fine {A B E : Type} {f : A → Result (core.result.Result B E)} : ∀ {xs : List A} {l : List B}, bald_par.each f xs = ok (l.map .Ok) → List.Forall₂ (fun x g => f x = ok (.Ok g)) xs l
  | [], l, h => by
    have := ok_injective h
    cases l with
    | nil => exact .nil
    | cons _ _ => cases this
  | x::xs, l, h => by
    obtain ⟨y,one,h⟩ := bound h
    obtain ⟨ys,rest,h⟩ := bound h
    have := ok_injective h
    cases l with
    | nil => cases this
    | cons g l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj this
      exact .cons one (each_fine rest)

theorem listed {T : Type} : ∀ xs : List T, Iterator.Yields { next := fun xs => ok (xs.head?,xs.tail) } xs xs
  | [] => .nil rfl
  | _::xs => .cons rfl (listed xs)

theorem fine {A U E : Type} {P : A → Option (core.result.Result U E) → Prop} {xs : List A} {os} (all : List.Forall₂ P xs os) : ∀ {l : List U}, l.map .Ok = os.filterMap id →
    ∃ rs : List (Option U), l = rs.filterMap id ∧ List.Forall₂ (fun x r => P x (r.map .Ok)) xs rs := by
  induction all with
  | nil => intro l h; exact ⟨[],by simpa using h,.nil⟩
  | @cons x o xs os one _ ih =>
    intro l h
    cases o with
    | none =>
      obtain ⟨rs,is,all⟩ := ih (l := l) (by simpa using h)
      exact ⟨none::rs,by simpa using is,.cons one all⟩
    | some o =>
      cases l with
      | nil => simp at h
      | cons u l =>
        simp only [List.map_cons,List.filterMap_cons_some (show id (some o) = some o from rfl),List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        obtain ⟨rs,is,all⟩ := ih h
        exact ⟨some u::rs,by simp [is],.cons one all⟩

/-- Of each row `Alias::at` is asked. -/
theorem row_ok {order : Bool} {oi : Std.Usize} {o : bald_coff.CoffObject (σ := σ)} {w : Std.U32} {r}
    (h : (Selection.add_objects.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6U32OptionResultAliasError (σ := σ) order).call_mut (o,oi) w = ok r) :
    r.2 = (o,oi) ∧ ∀ x, r.1 = x.map .Ok → Row o oi (UScalar.cast .Usize w) x := by
  change Selection.add_objects.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6U32OptionResultAliasError.call_mut order (o,oi) w = _ at h
  unfold Selection.add_objects.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6U32OptionResultAliasError.call_mut at h
  obtain ⟨i,cast,h⟩ := bound h
  cases ok_injective cast
  obtain ⟨a,read,h⟩ := bound h
  obtain ⟨x,turned,h⟩ := bound h
  cases ok_injective h
  refine ⟨rfl,fun y e => ?_⟩
  dsimp only at e
  subst e
  cases a with
  | Err e => have := ok_injective turned; cases y <;> cases this
  | Ok a =>
    have : a = y := by cases a <;> have := ok_injective turned <;> cases y <;> cases this <;> rfl
    subst this
    exact at_ok read

theorem object_ok {order : Bool} {oi : Std.Usize} {o : bald_coff.CoffObject (σ := σ)} {g : alloc.vec.Vec Alias}
    (h : (Selection.add_objects.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3CoffObjectResultVecAliasError (σ := σ) order).call () (oi,o) = ok (.Ok g)) : Aliases o oi g.val := by
  change Selection.add_objects.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3CoffObjectResultVecAliasError.call order () (oi,o) = _ at h
  unfold Selection.add_objects.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3CoffObjectResultVecAliasError.call at h
  obtain ⟨idx,index_,h⟩ := bound h
  obtain ⟨i,iter_,h⟩ := bound h
  cases ok_injective iter_
  obtain ⟨m,maps,h⟩ := bound h
  cases ok_injective maps
  obtain ⟨i,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨⟨l,e⟩,went,h⟩ := bound h
  cases e with
  | some e => cases ok_injective h
  | none =>
  obtain ⟨v,all,h⟩ := bound h
  cases ok_injective h
  have g_ : g.val = l := collected (listed l) all
  obtain ⟨os,calls,made⟩ := gathers (.ofSlice idx.weaks 0) (fun x r call => (row_ok call).1) went
  obtain ⟨rs,is,all⟩ := fine calls (by simpa using made)
  exact ⟨idx,rs,index_,by rw [g_,is],by simpa using all.imp fun w x call => (row_ok call).2 x rfl⟩

/-- **`add_objects`** without an error is `insert_groups` for the aliases that the objects have. -/
theorem objects_ok {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {prefer : Bool} {imports} {s s' : Selection}
    (h : Selection.add_objects order s par objects prefer imports = ok (.Ok (),s')) :
    ∃ groups, Selection.insert_groups order s par objects groups prefer imports = ok s' ∧ ∃ ys, ys.map (·.2) = objects.val ∧ ys.map (·.1.val) = List.range' 0 objects.val.length ∧
      List.Forall₂ (fun (y : Std.Usize × bald_coff.CoffObject (σ := σ)) g => Aliases y.2 y.1 g.val) ys groups.val := by
  unfold Selection.add_objects at h
  obtain ⟨i,iter_,h⟩ := bound h
  cases ok_injective iter_
  obtain ⟨e,enum_,h⟩ := bound h
  cases ok_injective enum_
  obtain ⟨m,maps,h⟩ := bound h
  cases ok_injective maps
  obtain ⟨r,asked,h⟩ := bound h
  obtain ⟨cf,br,h⟩ := bound h
  cases r with
  | Err e =>
    cases ok_injective br
    obtain ⟨r1,res,h⟩ := bound h
    cases ok_injective h
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at res
  | Ok groups =>
    cases ok_injective br
    obtain ⟨t,ins,h⟩ := bound h
    cases ok_injective h
    have room : objects.val.length ≤ Std.Usize.max := objects.property
    obtain ⟨ys,num,items,places⟩ := ParLaws.numbered_ok objects.val 0 (by omega)
    have calls := ParLaws.collect_fine (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (bald_coff.CoffObject (σ := σ)))
      (ParLaws.gives_iter par objects) num) _ _ asked
    exact ⟨groups,ins,ys,items,places,(each_fine calls).imp fun y g call => object_ok call⟩
#print axioms objects_ok

end PeWeakRust

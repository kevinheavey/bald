import IfuncPlaces
/-! Long chains of aliases are followed once. The table of what they lead to changes no answer. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)
variable {σ : Type} [Foreign σ]

/-- The table has for each name that it lists what following its aliases finds. -/
def Known (o : origins.Origins (σ := σ)) : Prop := ∀ id a, look o.known id = some a → lld.origin o.resolution id = ok a

theorem origin_known {o : origins.Origins (σ := σ)} (h : Known o) (id : bald_input_types.GlobalId) : origins.Origins.origin o id = lld.origin o.resolution id := by
  unfold origins.Origins.origin
  have get : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq o.known id = ok (look o.known id) :=
    std.collections.hash.map.HashMap.get.spec _ _ o.known id _root_.id (fun _ _ => rfl) (fun _ => rfl)
  simp only [std.collections.hash.map.HashMap.is_empty,bind_ok,get]
  split
  · rfl
  · cases a : look o.known id with
    | none => rfl
    | some a' => exact (h id a' a).symm

theorem place_known {o : origins.Origins (σ := σ)} (h : Known o) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (k : GotTarget) :
    origins.Origins.place o files k = resolver_place files o.resolution k := by
  cases k with
  | Local => rfl
  | Global id =>
    unfold origins.Origins.place
    simp only [origin_known h]
    unfold resolver_place
    simp only
    congr 1
    funext a
    cases a <;> simp only [core.option.Try.branch,bald_input_types.InputSymbolId.new,bind_ok]

/-- `add_names` does what `add_targets` does. -/
theorem shared_known (o : origins.Origins (σ := σ)) (hk : Known o) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (targets : Slice GotTarget) (lld : Bool) (place : GotTarget → Option Place)
    {t : IpltTable} {places} (h : Shared place t places) (few : t.keys.val.length + targets.val.length < 2^32)
    (knows : ∀ k ∈ targets.val, (if lld then ok none else resolver_place files o.resolution k) = ok (place k)) :
    ∃ u places', origins.Origins.add_names o t places files targets lld = ok (true,u,places') ∧ Shared place u places' ∧ Gains t u targets.val := by
  unfold origins.Origins.add_names
  simp only [std.collections.hash.map.HashMap.is_empty,bind_ok]
  by_cases l : lld = true
  · obtain ⟨u,q,run,rest⟩ := shared o.resolution files targets lld place h few knows
    exact ⟨u,q,by rw [ite_eq_left l]; exact run,rest⟩
  by_cases e : o.known.entries.isEmpty = true
  · obtain ⟨u,q,run,rest⟩ := shared o.resolution files targets lld place h few knows
    exact ⟨u,q,by rw [ite_eq_right l,ite_eq_left e]; exact run,rest⟩
  simp only [ite_eq_right l,ite_eq_right e,alloc.vec.Vec.is_empty,std.collections.hash.map.HashMap.reserve,alloc.vec.Vec.reserve,bind_ok,ite_self,core.slice.Slice.iter]
  let I : Nat → _ → Prop := fun n (x : core.slice.iter.Iter GotTarget × IpltTable × std.collections.hash.map.HashMap Place IpltSlotId) =>
    x.1 = ⟨targets,n⟩ ∧ Shared place x.2.1 x.2.2 ∧ Gains t x.2.1 (targets.val.take n)
  obtain ⟨⟨b,u,places'⟩,run,rfl,own,gains⟩ := LoopRun.run (fun x : core.slice.iter.Iter GotTarget × IpltTable × std.collections.hash.map.HashMap Place IpltSlotId =>
      origins.Origins.add_names_loop.body o o.known files lld x.1 x.2.1 x.2.2) targets.val.length I (fun x => x.1 = true ∧ Shared place x.2.1 x.2.2 ∧ Gains t x.2.1 targets.val) (by
      rintro n ⟨_,u,places'⟩ ⟨rfl,own,gains⟩
      cases d : targets.val.drop n with
      | nil =>
        refine .inr ⟨(true,u,places'),?_,rfl,own,?_⟩
        · simp only [origins.Origins.add_names_loop.body,LoopRounds.noItem targets n d,bind_ok,uncurry]
        · rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d)] at gains
      | cons k ks =>
        obtain ⟨next,_,mem⟩ := LoopRounds.item targets n k ks d
        have inside : n < targets.val.length := by
          by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at d; cases d
        have small := gains.size
        rw [List.length_take] at small
        simp only at small own
        have place_ : origins.Origins.place { o with known := o.known } files k = ok (place k) := by
          have := knows k mem
          rw [ite_eq_right l] at this
          exact (place_known hk files k).trans this
        obtain ⟨v,places'',run,own',more⟩ : ∃ v places'', origins.Origins.add_names_loop.body o o.known files lld ⟨targets,n⟩ u places' = ok (.cont (⟨targets,n+1⟩,v,places'')) ∧ Shared place v places'' ∧ Gains u v [k] := by
          unfold origins.Origins.add_names_loop.body
          simp only [next,bind_ok,uncurry]
          refine Exists.imp (fun v => Exists.imp fun q => And.imp_left fun x => (Straight.pass place_ _).trans x) ?_
          cases at_ : place k with
          | none =>
            obtain ⟨v,run,good,more,others,keep⟩ := enters own k (by omega)
            refine ⟨v,places',by simp only [run,bind_ok,uncurry,ite_true],⟨good,?_,?_⟩,more⟩
            · intro j s p x y
              have : j ≠ k := by rintro rfl; rw [at_] at y; cases y
              exact own.whole j s p (others j this ▸ x) y
            · intro p s x
              obtain ⟨j,y,z⟩ := own.real p s x
              exact ⟨j,keep _ _ y,z⟩
          | some p =>
            have look_ : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Place) (TupleVUT.Insts.CoreCmpEq bald_input_types.FileId.Insts.CoreCmpEq
                (core.option.Option.Insts.CoreCmpEq bald_input_types.SectionId.Insts.CoreCmpEq) core.cmp.EqU64) places' p = ok (look places' p) :=
              std.collections.hash.map.HashMap.get.spec _ _ places' p id (fun _ _ => rfl) (place_eq p)
            simp only [look_,bind_ok]
            cases there : look places' p with
            | some s =>
              obtain ⟨m,insert,own',more⟩ := takes own k at_ there
              exact ⟨{u with slots := m},places',by simp only [insert,bind_ok,uncurry,ite_true],own',more⟩
            | none =>
              obtain ⟨v,q,run,own',more⟩ := shared o.resolution files (Array.to_slice (Array.make 1#usize [k])) lld place own (by simp; omega) (by simpa using knows k mem)
              exact ⟨v,q,by simp only [lift,run,bind_ok,uncurry,ite_true],own',by simpa using more⟩
        refine .inl ⟨_,run,inside,rfl,own',?_⟩
        have : targets.val.take (n+1) = targets.val.take n ++ [k] := by
          rw [List.take_add_one]
          rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at d
          simp [List.getElem?_eq_getElem inside,d.1]
        rw [this]
        exact gains.trans more)
    0 (⟨targets,0⟩,t,places) ⟨rfl,h,Gains.nothing t⟩
  exact ⟨u,places',run,own,gains⟩
#print axioms shared_known
end IfuncSlots

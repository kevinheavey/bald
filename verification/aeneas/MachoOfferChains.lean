import MachoOfferTable
import MachoOfferStage

/-! What the aliases of a link add to its exports. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_exports
open MachoLink.Bald (Offering Selected)
open MachoOfferSymbol MachoOfferTable
open PartialLoop (bound pushed)
namespace MachoOfferChains
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

abbrev Cache := std.collections.hash.map.HashMap bald_macho_ids.ObjectId Definitions
abbrev Places := Name → Option (Option Std.Usize)

/-- What an export says of its name. -/
def sense (e : Export) : Std.U64 × Bool × bald_macho_dyld.ExportKind × Option Name := (e.addr,e.weak,e.kind,e.reexport)
abbrev Sense := Std.U64 × Bool × bald_macho_dyld.ExportKind × Option Name

/-- What is known of a name, by the place of its export. `hides` is what a name without an export stands for. -/
def means (hides : Name → Option Export) (places : Places) (exports : List Export) (n : Name) : Option Sense :=
  match places n with
  | some (some i) => (exports[i.val]?).map sense
  | some none => none
  | none => (hides n).map sense

def known (hides : Name → Option Export) (w : Found) : Name → Option Sense := means hides (find w.places) w.exports.val

/-- The state of the search. `start` has the places at its start, and `old` the exports that aren't aliases. -/
structure Sound (input : ExportInputs) (fine : Cache → Prop) (hides : Name → Option Export) (pairs : List (Name × Name)) (start : Places)
    (old : List Export) (w : Found) : Prop where
  input_ : w.input = input
  cache : fine w.hidden
  exports : ∃ new, w.exports.val = old++new ∧ (new.map (·.name)).Nodup ∧ ∀ e ∈ new, (∃ p ∈ pairs, p.2 = e.name) ∧
    (∃ i, find w.places e.name = some (some i)) ∧ known hides w e.name = some (sense e)
  places : ∀ n (i : Std.Usize), find w.places n = some (some i) → ∃ e, w.exports.val[i.val]? = some e ∧ e.name = n
  kept : ∀ n, find w.places n = none → start n = none

variable {input : ExportInputs} {fine : Cache → Prop} {hides : Name → Option Export} {pairs : List (Name × Name)} {start : Places} {old : List Export}

/-- What the search asks about the targets that have no export. -/
def Finds (input : ExportInputs) (fine : Cache → Prop) (hides : Name → Option Export) (pairs : List (Name × Name)) (start : Places) : Prop :=
  ∀ c n, fine c → (∃ p ∈ pairs, p.1 = n) → start n = none → ∃ c', unlisted input c n = ok (hides n,c') ∧ fine c'

def follows : bald_macho_aliases.settle.Meanings Found Name := ⟨Found.Insts.Bald_macho_aliasesSettleMeaningsSharedASliceU8.follow⟩

/-- What `follow` does for a name without an export. -/
def step (w : Found) (a : Name) (r : Option Export × Cache) : Result (Bool × Found) :=
  match r.1 with
  | none => ok (false,{ w with hidden := r.2 })
  | some e => do
    let (_,hm1) ← std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) (Shared0T.Insts.CoreHashHash
      (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher w.places a (some (alloc.vec.Vec.len w.exports))
    let v ← alloc.vec.Vec.push w.exports { e with «name» := a }
    ok (true,{ w with exports := v, places := hm1, hidden := r.2 })

/-- What it finds for the target. -/
def target (w : Found) (a r : Name) : Result (Option Export × Cache) :=
  match find w.places r with
  | none => unlisted w.input w.hidden r
  | some none => ok (none,w.hidden)
  | some (some i) => do
    let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_dyld.Export) w.exports i
    ok (some { e with «name» := a },w.hidden)

theorem follow_is {w : Found} {a r : Name} {t} (new : ∀ i, find w.places a ≠ some (some i)) (run : target w a r = ok t) : follows.follow w a r = step w a t := by
  unfold follows Found.Insts.Bald_macho_aliasesSettleMeaningsSharedASliceU8.follow
  unfold target at run
  simp only [get_is,bind_ok,bind_tc_ok]
  obtain ⟨t,c⟩ := t
  have rest : ∀ o : Option (Option Std.Usize), find w.places r = o → (do
      let (hm,target) ← match (generalizing := false) o with
        | none => do
          let (target1,hm1) ← unlisted w.input w.hidden r
          ok (hm1,target1)
        | some o2 => do
          let target1 ← match o2 with
            | none => ok none
            | some index => do
              let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_dyld.Export) w.exports index
              ok (some { e with «name» := a })
          ok (w.hidden,target1)
      ok (target,hm)) = ok (t,c) := by
    intro o at_
    rw [at_] at run
    cases o with
    | none => simp only at run ⊢; rw [run]; simp only [bind_ok,bind_tc_ok,uncurry_apply_pair]
    | some o =>
      cases o with
      | none => cases same run; simp only [bind_ok,bind_tc_ok,uncurry_apply_pair]
      | some i =>
        obtain ⟨e,one,run⟩ := bound run
        cases same run
        simp only [one,bind_ok,bind_tc_ok,uncurry_apply_pair]
  specialize rest _ rfl
  obtain ⟨⟨c',t'⟩,one,rest⟩ := bound rest
  cases same rest
  cases at_ : find w.places a with
  | some o =>
    cases o with
    | some i => exact absurd at_ (new i)
    | none =>
      simp only [bind_ok,bind_tc_ok] at one ⊢
      refine (Straight.pass one _).trans ?_
      cases t <;> rfl
  | none =>
      simp only [bind_ok,bind_tc_ok] at one ⊢
      refine (Straight.pass one _).trans ?_
      cases t <;> rfl

private theorem indexed {v : alloc.vec.Vec Export} {i : Std.Usize} {e : Export} (at_ : v.val[i.val]? = some e) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_dyld.Export) v i = ok e := MachoOfferSymbol.at_vec at_

/-- What it finds is what the name means. -/
theorem target_is {w : Found} (sound : Sound input fine hides pairs start old w) (finds : Finds input fine hides pairs start) {a r : Name} (mem : (r,a) ∈ pairs) :
    ∃ t c, target w a r = ok (t,c) ∧ fine c ∧ t.map sense = known hides w r := by
  unfold target known means
  cases at_ : find w.places r with
  | none =>
    obtain ⟨c,run,fine_⟩ := finds w.hidden r sound.cache ⟨_,mem,rfl⟩ (sound.kept _ at_)
    exact ⟨_,c,by simp only [sound.input_]; exact run,fine_,rfl⟩
  | some o =>
    cases o with
    | none => exact ⟨none,_,rfl,sound.cache,rfl⟩
    | some i =>
      obtain ⟨e,there,_⟩ := sound.places _ _ at_
      exact ⟨some { e with «name» := a },_,by simp only [indexed there,bind_ok,bind_tc_ok],sound.cache,by simp [there,sense]⟩

/-- Another alias, with what its target says. -/
theorem sound_more {w : Found} (sound : Sound input fine hides pairs start old w) (room : old.length+pairs.length ≤ Std.Usize.max) {a r : Name}
    (mem : (r,a) ∈ pairs) (new : known hides w a = none) (free : ∀ i, find w.places a ≠ some (some i)) (e : Export) {c : Cache} (fine_ : fine c) :
    ∃ w', step w a (some e,c) = ok (true,w') ∧ known hides w' = Function.update (known hides w) a (some (sense e)) ∧
      Sound input fine hides pairs start old w' := by
  obtain ⟨more,exports,once,each⟩ := sound.exports
  have few : more.length < pairs.length := by
    have : (a :: more.map (·.name)).Nodup := List.nodup_cons.mpr ⟨fun m => by
      obtain ⟨e,m,is⟩ := List.mem_map.mp m
      obtain ⟨_,⟨i,at_⟩,_⟩ := each e m
      exact free i (by rw [← is]; exact at_),once⟩
    have sub : (a :: more.map (·.name)) ⊆ pairs.map (·.2) := by
      intro n m
      rcases List.mem_cons.mp m with rfl | m
      · exact List.mem_map.mpr ⟨_,mem,rfl⟩
      · obtain ⟨e,there,is⟩ := List.mem_map.mp m
        obtain ⟨⟨p,mem,at_⟩,_⟩ := each e there
        exact List.mem_map.mpr ⟨p,mem,at_.trans is⟩
    have := (this.subperm sub).length_le
    simp at this; omega
  have long : w.exports.val.length = old.length+more.length := by rw [exports]; simp
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec w.exports { e with «name» := a } (by omega))
  obtain ⟨_,places,insert,now⟩ := insert_is (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash (U8.Insts.CoreHashHash (σ := σ))))
    (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) w.places a (some (alloc.vec.Vec.len w.exports))
  have size : (alloc.vec.Vec.len w.exports).val = w.exports.val.length := by simp
  have at_new : v.val[(alloc.vec.Vec.len w.exports).val]? = some { e with «name» := a } := by rw [is,size]; simp
  have at_old : ∀ (i : Nat) x, w.exports.val[i]? = some x → v.val[i]? = some x := fun i x h => by
    rw [is,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have means_ : known hides { w with exports := v, places := places, hidden := c } = Function.update (known hides w) a (some (sense e)) := by
    funext n
    unfold known means
    simp only
    rw [now]
    by_cases g : n = a
    · subst g; rw [Function.update_self,Function.update_self]; simp only [at_new]; rfl
    · rw [Function.update_of_ne g,Function.update_of_ne g]
      cases at_ : find w.places n with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some i =>
          obtain ⟨x,there,_⟩ := sound.places _ _ at_
          simp only [there,at_old _ _ there]
  refine ⟨{ w with exports := v, places := places, hidden := c },?_,means_,?_⟩
  · unfold step
    simp only [insert,push,bind_ok,bind_tc_ok,uncurry_apply_pair]
  · refine ⟨sound.input_,fine_,⟨more++[{ e with «name» := a }],by simp only [is,exports,List.append_assoc],?_,?_⟩,?_,?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨once,by simp,?_⟩
      rintro n m _ o rfl
      obtain rfl : n = a := by simpa using o
      obtain ⟨e,m,is⟩ := List.mem_map.mp m
      obtain ⟨_,⟨i,at_⟩,_⟩ := each e m
      exact free i (by rw [← is]; exact at_)
    · intro x m
      rw [means_]
      rcases List.mem_append.mp m with m | m
      · obtain ⟨p,⟨i,at_⟩,k⟩ := each x m
        have g : x.name ≠ a := fun g => free i (g ▸ at_)
        refine ⟨p,⟨i,?_⟩,by rw [Function.update_of_ne g]; exact k⟩
        simp only [now]; rw [Function.update_of_ne g]; exact at_
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨⟨_,mem,rfl⟩,⟨alloc.vec.Vec.len w.exports,by simp only [now]; rw [Function.update_self]⟩,by simp only [Function.update_self]; rfl⟩
    · intro n i at_
      simp only [now] at at_
      by_cases g : n = a
      · subst g
        rw [Function.update_self] at at_
        cases at_
        exact ⟨_,at_new,rfl⟩
      · rw [Function.update_of_ne g] at at_
        obtain ⟨x,there,is⟩ := sound.places _ _ at_
        exact ⟨x,at_old _ _ there,is⟩
    · intro n at_
      simp only [now] at at_
      by_cases g : n = a
      · subst g; rw [Function.update_self] at at_; cases at_
      · rw [Function.update_of_ne g] at at_; exact sound.kept _ at_

/-- **The search as `settle` needs it.** -/
theorem keeps (finds : Finds input fine hides pairs start) (room : old.length+pairs.length ≤ Std.Usize.max) :
    MachoAliasChains.Keeps (follows (σ := σ)) (known hides) (Sound input fine hides pairs start old) pairs := by
  intro w a r mem new sound
  have free : ∀ i, find w.places a ≠ some (some i) := fun i at_ => by
    obtain ⟨e,there,_⟩ := sound.places _ _ at_
    unfold known means at new
    simp [at_,there] at new
  obtain ⟨t,c,run,fine_,is⟩ := target_is sound finds mem
  rw [follow_is free run]
  cases k : known hides w r with
  | none =>
    rw [k] at is
    obtain rfl : t = none := by simpa using is
    exact ⟨_,rfl,rfl,⟨sound.input_,fine_,sound.exports,sound.places,sound.kept⟩⟩
  | some m =>
    rw [k] at is
    obtain ⟨e,rfl,rfl⟩ := Option.map_eq_some_iff.mp is
    exact sound_more sound room mem new free e fine_
#print axioms follow_is
#print axioms keeps

/-! ## The places at the start -/

/-- What `places` gives. -/
structure Placed (pairs : List (Name × Name)) (old : List Export) (m : Places) : Prop where
  exports : ∀ n (i : Std.Usize), m n = some (some i) → ∃ e, old[i.val]? = some e ∧ e.name = n
  aliases : ∀ p ∈ pairs, m p.2 ≠ none
  waits : ∀ n, m n = some none → ∃ p ∈ pairs, p.2 = n
  has : ∀ e ∈ old, (∃ p ∈ pairs, p.1 = e.name ∨ p.2 = e.name) → ∃ i, m e.name = some (some i)

theorem first {pairs : Slice (Name × Name)} {w : std.collections.hash.map.HashMap Name (Option Std.Usize)}
    (run : places_loop0 (σ := σ) ⟨pairs,0⟩ ⟨[]⟩ = ok w) :
    (∀ n, find w n = none ∨ find w n = some none ∧ ∃ p ∈ pairs.val, p.2 = n) ∧ ∀ p ∈ pairs.val, find w p.2 = some none := by
  refine PartialPicks.over (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := pairs.val)
    (fun rest (u : std.collections.hash.map.HashMap Name (Option Std.Usize)) => (∀ p ∈ rest, p ∈ pairs.val) ∧
      (∀ n, find u n = none ∨ find u n = some none ∧ ∃ p ∈ pairs.val, p.2 = n) ∧ ∀ p ∈ pairs.val, p ∈ rest ∨ find u p.2 = some none)
    (fun w => (∀ n, find w n = none ∨ find w n = some none ∧ ∃ p ∈ pairs.val, p.2 = n) ∧ ∀ p ∈ pairs.val, find w p.2 = some none) ?_ ?_
    (core.iter.traits.iterator.Iterator.Yields.ofSlice pairs 0) ⟨fun _ h => h,fun _ => .inl rfl,fun _ h => .inl h⟩ run
  · rintro i j ⟨r,a⟩ rest u o next ⟨from_,only_,all⟩ h
    have h : places_loop0.body (σ := σ) i u = ok o := h
    unfold places_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    obtain ⟨_,u',insert,now⟩ := insert_is (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash (U8.Insts.CoreHashHash (σ := σ))))
      (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) u a (none : Option Std.Usize)
    simp only [bind_ok,uncurry_apply_pair,insert] at h
    have here := from_ _ List.mem_cons_self
    refine ⟨u',(same h).symm,fun p m => from_ p (List.mem_cons_of_mem _ m),fun n => ?_,fun p m => ?_⟩
    · rw [now]
      by_cases g : n = a
      · subst g; exact .inr ⟨Function.update_self ..,_,here,rfl⟩
      · rw [Function.update_of_ne g]; exact only_ n
    · rw [now]
      by_cases g : p.2 = a
      · rw [g]; exact .inr (Function.update_self ..)
      · rw [Function.update_of_ne g]
        exact (all p m).imp_left fun m => (List.mem_cons.mp m).resolve_left fun e => g (by rw [e])
  · rintro i j u o next ⟨_,only_,all⟩ h
    have h : places_loop0.body (σ := σ) i u = ok o := h
    unfold places_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    exact ⟨u,(same h).symm,only_,fun p m => (all p m).resolve_left (by simp)⟩
#print axioms first

/-- Whether the only alias, if there is one, has to do with an export. -/
def matters (single : Option (Name × Name)) (e : Export) : Bool := match single with
  | none => true
  | some (r,a) => decide (e.name = r) || decide (e.name = a)

theorem asked (single : Option (Name × Name)) (e : Export) : core.option.Option.is_none_or
    places.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared2SliceU8Shared3SliceU8Bool single e = ok (matters single e) := by
  cases single with
  | none => rfl
  | some p =>
    obtain ⟨r,a⟩ := p
    show (do
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 e.name r
      if b then ok true else core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 e.name a) = _
    unfold matters
    rw [plainly,plainly]
    by_cases g : e.name = r <;> simp [g]

theorem second {pairs : List (Name × Name)} {single : Option (Name × Name)} {old : Slice Export} {u w : std.collections.hash.map.HashMap Name (Option Std.Usize)}
    (only_ : ∀ n, find u n = none ∨ find u n = some none ∧ ∃ p ∈ pairs, p.2 = n) (all : ∀ p ∈ pairs, find u p.2 = some none)
    (one : ∀ e : Export, (∃ p ∈ pairs, p.1 = e.name ∨ p.2 = e.name) → matters single e = true)
    (run : places_loop1 (σ := σ) ⟨⟨old,0⟩,0#usize⟩ single u = ok w) : Placed pairs old.val (find w) := by
  obtain ⟨xs,yields,are,has⟩ := PartialPicks.enumerated old 0#usize _ rfl
  refine PartialPicks.over (it := core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter _)) (xs := xs)
    (fun rest (u : std.collections.hash.map.HashMap Name (Option Std.Usize)) => (∀ p ∈ rest, old.val[p.1.val]? = some p.2) ∧
      (∀ n (i : Std.Usize), find u n = some (some i) → ∃ e, old.val[i.val]? = some e ∧ e.name = n) ∧ (∀ p ∈ pairs, find u p.2 ≠ none) ∧
      (∀ n, find u n = some none → ∃ p ∈ pairs, p.2 = n) ∧
      ∀ e ∈ old.val, (∃ p ∈ pairs, p.1 = e.name ∨ p.2 = e.name) → (∃ q ∈ rest, q.2 = e) ∨ ∃ i, find u e.name = some (some i))
    (fun w => Placed pairs old.val (find w)) ?_ ?_ yields
    ⟨are,fun n i at_ => ?_,fun p m => by rw [all p m]; simp,fun n at_ => ?_,fun e m _ => ?_⟩ run
  · rintro i j ⟨k,e⟩ rest u o next ⟨from_,exports,aliases,waits,more⟩ h
    have h : places_loop1.body (σ := σ) single i u = ok o := h
    unfold places_loop1.body at h
    rw [show core.iter.adapters.enumerate.IteratorEnumerate.next _ i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair,asked] at h
    have here := from_ _ List.mem_cons_self
    split at h
    · obtain ⟨_,u',insert,now⟩ := insert_is (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash (U8.Insts.CoreHashHash (σ := σ))))
        (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) u e.name (some k)
      simp only [insert,bind_ok,uncurry_apply_pair] at h
      refine ⟨u',(same h).symm,fun p m => from_ p (List.mem_cons_of_mem _ m),fun n i at_ => ?_,fun p m => ?_,fun n at_ => ?_,fun f m link => ?_⟩
      · rw [now] at at_
        by_cases g : n = e.name
        · subst g; rw [Function.update_self] at at_; cases at_; exact ⟨e,here,rfl⟩
        · rw [Function.update_of_ne g] at at_; exact exports n i at_
      · rw [now]
        by_cases g : p.2 = e.name
        · rw [g,Function.update_self]; simp
        · rw [Function.update_of_ne g]; exact aliases p m
      · rw [now] at at_
        by_cases g : n = e.name
        · subst g; rw [Function.update_self] at at_; cases at_
        · rw [Function.update_of_ne g] at at_; exact waits n at_
      · rw [now]
        by_cases g : f.name = e.name
        · rw [g,Function.update_self]; exact .inr ⟨_,rfl⟩
        · rw [Function.update_of_ne g]
          exact (more f m link).imp_left fun ⟨q,m,is⟩ => ⟨q,(List.mem_cons.mp m).resolve_left fun h => g (by rw [← is,h]),is⟩
    · rename_i no_
      refine ⟨u,(same h).symm,fun p m => from_ p (List.mem_cons_of_mem _ m),exports,aliases,waits,fun f m link => ?_⟩
      exact (more f m link).imp_left fun ⟨q,m,is⟩ => ⟨q,(List.mem_cons.mp m).resolve_left fun h => no_ (one _ (by rw [← is,h] at link; exact link)),is⟩
  · rintro i j u o next ⟨_,exports,aliases,waits,more⟩ h
    have h : places_loop1.body (σ := σ) single i u = ok o := h
    unfold places_loop1.body at h
    rw [show core.iter.adapters.enumerate.IteratorEnumerate.next _ i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    exact ⟨u,(same h).symm,exports,aliases,waits,fun e m link => (more e m link).resolve_left (by simp)⟩
  · rcases only_ n with h | ⟨h,_⟩ <;> rw [h] at at_ <;> cases at_
  · rcases only_ n with h | ⟨_,h⟩
    · rw [h] at at_; cases at_
    · exact h
  · obtain ⟨i,_,at_⟩ := List.mem_iff_getElem?.mp m |>.imp fun i h => And.intro trivial h
    obtain ⟨p,m,_,is⟩ := has i e (Nat.zero_le _) at_
    exact .inl ⟨p,m,is⟩
#print axioms asked
#print axioms second

theorem placed {pairs : Slice (Name × Name)} {old : Slice Export} {w : std.collections.hash.map.HashMap Name (Option Std.Usize)}
    (run : places (σ := σ) pairs old = ok w) : Placed pairs.val old.val (find w) := by
  unfold places at run
  obtain ⟨single,one,run⟩ := bound run
  obtain ⟨c,_,run⟩ := bound run
  obtain ⟨f,_,run⟩ := bound run
  obtain ⟨m,empty,run⟩ := bound run
  obtain rfl : ⟨[]⟩ = m := same empty
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨pairs,0⟩ = i := same at_
  obtain ⟨u,sweep,run⟩ := bound run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨old,0⟩ = i := same at_
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨⟨old,0⟩,0#usize⟩ = i := same at_
  obtain ⟨only_,all⟩ := first sweep
  refine second only_ all (fun e link => ?_) run
  split at one
  · rename_i long
    obtain ⟨⟨r,a⟩,at_,one⟩ := bound one
    cases same one
    obtain ⟨p,m,is⟩ := link
    have l : pairs.val.length = 1 := by simpa using congrArg UScalar.val long
    obtain ⟨q,only_⟩ := List.length_eq_one_iff.mp l
    have here : q = (r,a) := by
      unfold Slice.index_usize at at_
      simp [only_] at at_
      exact at_
    rw [only_,List.mem_singleton] at m
    subst m; subst here
    unfold matters
    rcases is with is | is <;> simp_all
  · cases same one; rfl
#print axioms placed

/-! ## The Rust -/

private theorem collected {α I : Type} {it : core.iter.traits.iterator.Iterator I α} {i : I} {xs : List α} (yields : it.Yields i xs) {v}
    (h : core.iter.traits.iterator.Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec α) i = ok v) : v.val = xs := by
  by_cases few : xs.length ≤ Std.Usize.max
  · obtain ⟨w,run,is⟩ := yields.collect few
    rw [same (h.symm.trans run)]; exact is
  · simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,Std.bind_ok] at h
    rw [yields.contents] at h
    simp [few] at h

private theorem mapped {I T F U : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T U)
    (f : F) (g : T → U) (call : ∀ x ∈ xs, fn.call_mut f x = ok (g x,f)) :
    (core.iter.traits.iterator.IteratorMap it fn).Yields ⟨i,f⟩ (xs.map g) := by
  induction h with
  | @nil s t stop => exact .nil (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons s t x xs step _ ih =>
    refine .cons (t := ⟨t,f⟩) ?_ (ih fun y hy => call y (List.mem_cons_of_mem _ hy))
    simp [core.iter.adapters.map.Map.next,step,call x (List.mem_cons_self ..)]

/-- The translation of `settle` for this crate is the one that its proof is about. -/
theorem settle_same (pairs : Slice (Name × Name)) (q : alloc.vec.Vec Std.Usize) (f : Found) (w : Parked) :
    bald_macho_exports.bald_macho_aliases.settle.settle (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) Found.Insts.Bald_macho_aliasesSettleMeaningsSharedASliceU8
      Parked.Insts.Bald_macho_aliasesSettleWaitingSharedASliceU8 pairs q f w =
    _root_.bald_macho_aliases.settle.settle (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) (follows (σ := σ)) waits pairs q f w := by
  with_unfolding_all rfl

/-- The bytes of the names. -/
def Spelled (names : List (String × String)) (pairs : List (Name × Name)) : Prop :=
  names.map (fun p => do let r ← alloc.string.String.as_bytes p.1; let a ← alloc.string.String.as_bytes p.2; ok (r,a)) = pairs.map ok

/-- **What `add_aliases` returns.** -/
theorem searched {input : ExportInputs} {pairs : List (Name × Name)} {fine : Cache → Prop} {hides : Name → Option Export} {v w : alloc.vec.Vec Export}
    (spelled : Spelled input.aliases.val pairs) (few : 2*pairs.length ≤ Std.Usize.max) (apart : (pairs.map (·.2)).Nodup)
    (new : ∀ p ∈ pairs, ∀ e ∈ v.val, e.name ≠ p.2) (empty : fine ⟨[]⟩) (finds : ∀ start, Placed pairs v.val start → Finds input fine hides pairs start)
    (run : add_aliases input v = ok w) : ∃ start f, Placed pairs v.val start ∧ Sound input fine hides pairs start v.val f ∧ f.exports = w ∧
      ∃ q, MachoAliasChains.Settled pairs (means hides start v.val) (known hides f) q := by
  unfold add_aliases at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨input.aliases,0⟩ = i := same at_
  obtain ⟨m,at_,run⟩ := bound run
  obtain rfl : ⟨⟨input.aliases,0⟩,()⟩ = m := same at_
  obtain ⟨names,gather,run⟩ := bound run
  obtain ⟨start,table,run⟩ := bound run
  obtain ⟨cache,at_,run⟩ := bound run
  obtain rfl : ⟨[]⟩ = cache := same at_
  obtain ⟨u,room,run⟩ := bound run
  obtain ⟨q,order,run⟩ := bound run
  obtain ⟨idle,at_,run⟩ := bound run
  have is : names.val = pairs := by
    classical
    let read (p : String × String) : Name × Name :=
      if h : ∃ q, (do let r ← alloc.string.String.as_bytes p.1; let a ← alloc.string.String.as_bytes p.2; ok (r,a)) = ok q then h.choose else (.from [] (by simp),.from [] (by simp))
    have each : ∀ p ∈ input.aliases.val, (do let r ← alloc.string.String.as_bytes p.1; let a ← alloc.string.String.as_bytes p.2; ok (r,a)) = ok (read p) := by
      intro p m
      have : (do let r ← alloc.string.String.as_bytes p.1; let a ← alloc.string.String.as_bytes p.2; ok (r,a)) ∈ pairs.map ok := by
        unfold Spelled at spelled
        rw [← spelled]; exact List.mem_map.mpr ⟨p,m,rfl⟩
      obtain ⟨q,_,is⟩ := List.mem_map.mp this
      have h : ∃ q, (do let r ← alloc.string.String.as_bytes p.1; let a ← alloc.string.String.as_bytes p.2; ok (r,a)) = ok q := ⟨q,is.symm⟩
      show _ = ok (dite _ _ _)
      rw [dite_eq_left h]; exact h.choose_spec
    rw [collected (mapped (core.iter.traits.iterator.Iterator.Yields.ofSlice input.aliases 0) _ () read (fun p m => ?_)) gather]
    · have : (input.aliases.val.map read).map (ok : _ → Result (Name × Name)) = pairs.map ok := by
        rw [List.map_map,← spelled]
        exact List.map_congr_left fun p m => (each p m).symm
      exact List.map_injective_iff.mpr (fun _ _ h => same h) this
    · obtain ⟨r,one,rest⟩ := bound (each p m)
      obtain ⟨a,two,rest⟩ := bound rest
      show (do
        let s ← alloc.string.String.as_bytes p.1
        let s1 ← alloc.string.String.as_bytes p.2
        ok ((s,s1),())) = _
      simp only [one,two,bind_ok,bind_tc_ok,← same rest]
  have whole {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  replace table := placed table
  rw [whole,whole,is] at table
  obtain ⟨rfl,fits⟩ : v = u ∧ v.val.length+pairs.length ≤ Std.Usize.max := by
    unfold alloc.vec.Vec.reserve at room
    split at room
    · rename_i h; exact ⟨same room,by simpa [is] using h⟩
    · simp at room
  have empty_ : ∀ r, parked idle r = [] := by
    unfold Parked.Insts.CoreDefaultDefault.default at at_
    obtain ⟨h,one,at_⟩ := bound at_
    cases same at_; cases same one
    intro r; rfl
  obtain ⟨xs,yields,are⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len names)
  have order := collected yields order
  have order : q.val.map (·.val) = List.range pairs.length := by rw [order,are]; simp [is,List.range_eq_range']
  have open_ : ∀ p ∈ pairs, means hides (find start) v.val p.2 = none := by
    intro p m
    unfold means
    cases at_ : find start p.2 with
    | none => exact absurd at_ (table.aliases p m)
    | some o =>
      cases o with
      | none => rfl
      | some i =>
        obtain ⟨e,there,is⟩ := table.exports _ _ at_
        exact absurd is (new p m e (List.mem_of_getElem? there))
  rw [settle_same] at run
  have sound : Sound input fine hides pairs (find start) v.val ⟨input,v,start,⟨[]⟩⟩ :=
    ⟨rfl,empty,⟨[],by simp,by simp,by simp⟩,table.exports,fun _ h => h⟩
  obtain ⟨f,w',settle,settled,sound'⟩ := MachoAliasChains.settle_keeps (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) (pairs := alloc.vec.Vec.deref names) (q := q)
    (known := known hides) (good := Sound input fine hides pairs (find start) v.val)
    (by rw [whole,is]; exact keeps (finds _ table) fits) parks (by rw [whole,is]; exact apart) (by rw [whole,is]; exact few) (by rw [whole,is]; exact order)
    ⟨input,v,start,⟨[]⟩⟩ idle (by rw [whole,is]; exact open_) empty_ sound
  rw [settle] at run
  simp only [bind_ok,bind_tc_ok,uncurry_apply_pair] at run
  rw [whole,is] at settled
  exact ⟨_,f,table,sound',same run,_,settled⟩
#print axioms searched

/-! ## In the words of the claim -/

/-- Where an export leads, by what it says of its name. -/
def aim (base : Nat) (s : Sense) : MachoLink.ExportTarget := match s.2.2.1 with
  | .Regular => .regular (base+s.1.val)
  | .Absolute => .absolute s.1.val
  | .ThreadLocal => .threadLocal (base+s.1.val)

theorem seen_is (base : Nat) (e : Export) : seen base e = ⟨nameOf e.name,aim base (sense e),e.weak⟩ := by
  unfold seen aim sense
  cases e.kind <;> rfl

/-- What the search asks of the command, the objects and the table of names. `pairs` has the names of the aliases, and `hides` what a name without an export
stands for. -/
structure Aliased (input : ExportInputs) (t : Offering) (x : Selected) (pairs : List (Name × Name)) (fine : Cache → Prop) (hides : Name → Option Export) : Prop where
  spelled : Spelled input.aliases.val pairs
  few : 2*pairs.length ≤ Std.Usize.max
  /-- Each alias has one target, and no definition of its own. -/
  apart : (pairs.map (·.2)).Nodup
  new : ∀ p ∈ pairs, ∀ e, MachoOfferList.Own t x e → e.name ≠ nameOf p.2
  /-- The tables have the end of each chain. With `-dead_strip`, Bald forgets aliases that nothing uses. Then what they stand for isn't there either. -/
  tabled : ∀ r s, (∃ p ∈ pairs, p.2 = s) → MachoAliasChains.Leads pairs some s r → (nameOf r,nameOf s) ∈ t.aliases
  chains : ∀ n a, (n,a) ∈ t.aliases → (∃ y, t.Is x n y) → ∃ r s, (∃ p ∈ pairs, p.2 = s) ∧ MachoAliasChains.Leads pairs some s r ∧ nameOf r = n ∧ nameOf s = a
  own : ∀ e, MachoOfferList.Own t x e → t.Is x e.name (e.target,e.weak)
  single : ∀ n y z, t.Is x n y → t.Is x n z → y.2 = z.2
  empty : fine ⟨[]⟩
  /-- The answers about names that have no export: the lookup returns, what it finds is right, and it finds what there is. -/
  hidden : ∀ p ∈ pairs, (∀ q ∈ pairs, q.2 ≠ p.1) → (∀ e, MachoOfferList.Own t x e → e.name ≠ nameOf p.1) →
    (∀ c, fine c → ∃ c', unlisted input c p.1 = ok (hides p.1,c') ∧ fine c') ∧
    (∀ e, hides p.1 = some e → e.reexport = none ∧ t.Is x (nameOf p.1) (aim input.base.val (sense e),e.weak)) ∧
    ∀ y, t.Is x (nameOf p.1) y → (hides p.1).isSome = true

theorem ends {pairs : List (Name × Name)} {start : Name → Option Sense} {s : Name} {m : Sense} :
    MachoAliasChains.Leads pairs start s m ↔ ∃ r, MachoAliasChains.Leads pairs some s r ∧ start r = some m := by
  constructor
  · intro h
    induction h with
    | @here s m own at_ => exact ⟨s,.here own rfl,at_⟩
    | through mem _ ih => obtain ⟨r,leads,at_⟩ := ih; exact ⟨r,.through mem leads,at_⟩
  · rintro ⟨r,h,at_⟩
    generalize e : (some : Name → Option Name) = f at h
    induction h with
    | @here s m own is => subst e; cases is; exact .here own at_
    | through mem _ ih => exact .through mem (ih at_)

/-- The end of a chain isn't an alias, and it is the target of one. -/
theorem last {pairs : List (Name × Name)} {s r : Name} (h : MachoAliasChains.Leads pairs some s r) : (∀ q ∈ pairs, q.2 ≠ r) ∧ (r = s ∨ ∃ p ∈ pairs, p.1 = r) := by
  generalize e : (some : Name → Option Name) = f at h
  induction h with
  | @here s m own is => subst e; cases is; exact ⟨own,.inl rfl⟩
  | @through real s m mem _ ih =>
    obtain ⟨own,is⟩ := ih
    refine ⟨own,.inr ?_⟩
    rcases is with rfl | h
    · exact ⟨_,mem,rfl⟩
    · exact h

/-- **What the aliases add.** -/
theorem added {input : ExportInputs} {t : Offering} {x : Selected} {pairs : List (Name × Name)} {fine : Cache → Prop} {hides : Name → Option Export}
    (h : Aliased input t x pairs fine hides) : MachoOfferList.Added input t x where
  none_ none_ e lists := by
    cases lists with
    | symbol row shows meant => exact .inl ⟨_,_,_,_,row,shows,meant,rfl⟩
    | common at_ => exact .inr ⟨_,_,at_,rfl⟩
    | «alias» mem _ is =>
      obtain ⟨_,_,⟨p,m,_⟩,_⟩ := h.chains _ _ mem ⟨_,is⟩
      have := h.spelled
      unfold Spelled at this
      rw [none_] at this
      simp at this
      subst this; cases m
  some_ _ v w fromOwn all run := by
    have unexported : ∀ n : Name, (∀ e ∈ v.val, e.name ≠ n) → ∀ e, MachoOfferList.Own t x e → e.name ≠ nameOf n := by
      intro n no_ e own is
      obtain ⟨f,mem,rfl⟩ := all e own
      exact no_ f mem (MachoOfferStage.name_inj is)
    obtain ⟨start,f,placed,sound,rfl,q,settled⟩ := searched h.spelled h.few h.apart
      (fun p m e mem is => h.new p m _ (fromOwn e mem).2 (by rw [seen_is]; exact congrArg nameOf is)) h.empty (by
        rintro start placed c n fine_ ⟨p,m,rfl⟩ none_
        exact (h.hidden p m (fun q mq is => placed.aliases q mq (by rw [is]; exact none_)) (unexported _ fun e me is => by
          obtain ⟨i,at_⟩ := placed.has e me ⟨p,m,.inl is.symm⟩
          rw [is,none_] at at_; cases at_)).1 c fine_) run
    -- What the end of a chain stands for.
    have meant : ∀ p ∈ pairs, (∀ q ∈ pairs, q.2 ≠ p.1) → (∀ m, means hides start v.val p.1 = some m → m.2.2.2 = none ∧ t.Is x (nameOf p.1) (aim input.base.val m,m.2.1)) ∧
        ∀ y, t.Is x (nameOf p.1) y → ∃ m, means hides start v.val p.1 = some m ∧ m.2.1 = y.2 := by
      intro p m end_
      unfold means
      cases at_ : start p.1 with
      | none =>
        obtain ⟨_,right,some_⟩ := h.hidden p m end_ (unexported _ fun e me is => by
          obtain ⟨i,at'⟩ := placed.has e me ⟨p,m,.inl is.symm⟩
          rw [is,at_] at at'; cases at')
        refine ⟨fun k is => ?_,fun y is => ?_⟩
        · obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp is
          exact right e found
        · obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp (some_ y is)
          exact ⟨sense e,by simp [found],h.single _ _ _ (right e found).2 is⟩
      | some o =>
        cases o with
        | none => obtain ⟨q,mq,is⟩ := placed.waits _ at_; exact absurd is (end_ q mq)
        | some i =>
          obtain ⟨e,there,name_⟩ := placed.exports _ _ at_
          obtain ⟨plain,own⟩ := fromOwn e (List.mem_of_getElem? there)
          have is_ := h.own _ own
          rw [seen_is,name_] at is_
          simp only [there,Option.map_some]
          exact ⟨fun k is => by cases is; exact ⟨plain,is_⟩,fun y is => ⟨_,rfl,h.single _ _ _ is_ is⟩⟩
    obtain ⟨more,exports,_,each⟩ := sound.exports
    refine ⟨fun e mem => ?_,fun e lists => ?_⟩
    · rw [exports] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨(fromOwn e mem).1,.inl (fromOwn e mem).2.lists⟩
      · obtain ⟨⟨p,m,is⟩,_,known_⟩ := each e mem
        obtain ⟨r,chain,start_⟩ := ends.mp ((settled.exactly _ _).mp known_)
        obtain ⟨end_,rfl | ⟨q,mq,rfl⟩⟩ := last chain
        · exact absurd is (end_ p m)
        · obtain ⟨plain,is_⟩ := (meant q mq end_).1 _ start_
          refine ⟨plain,?_⟩
          cases c : t.concealed (nameOf e.name) with
          | true => right; rfl
          | false =>
            left; rw [seen_is]
            exact .alias (h.tabled _ _ ⟨p,m,is⟩ chain) c is_
    · have direct : MachoOfferList.Own t x e → ∃ f_ ∈ f.exports.val, nameOf f_.name = e.name ∧ f_.weak = e.weak := by
        intro own
        obtain ⟨g,mem,rfl⟩ := all e own
        exact ⟨g,by rw [exports]; exact List.mem_append_left _ mem,rfl,rfl⟩
      cases lists with
      | symbol row shows meant => exact direct (.inl ⟨_,_,_,_,row,shows,meant,rfl⟩)
      | common at_ => exact direct (.inr ⟨_,_,at_,rfl⟩)
      | «alias» mem _ is =>
        obtain ⟨r,s,⟨p,m,rfl⟩,chain,rfl,rfl⟩ := h.chains _ _ mem ⟨_,is⟩
        obtain ⟨end_,rfl | ⟨q,mq,rfl⟩⟩ := last chain
        · exact absurd rfl (end_ p m)
        · obtain ⟨k,start_,weak⟩ := (meant q mq end_).2 _ is
          have known_ := (settled.exactly _ _).mpr (ends.mpr ⟨_,chain,start_⟩)
          unfold known means at known_
          cases at_ : find f.places p.2 with
          | none => exact absurd (sound.kept _ at_) (placed.aliases p m)
          | some o =>
            cases o with
            | none => rw [at_] at known_; cases known_
            | some i =>
              obtain ⟨g,there,name_⟩ := sound.places _ _ at_
              simp only [at_,there,Option.map_some] at known_
              cases known_
              exact ⟨g,List.mem_of_getElem? there,by rw [name_],weak⟩
#print axioms added

end MachoOfferChains

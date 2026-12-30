import PeQueueShelves

/-! **`read_libraries`**: reading several large libraries at once is reading them one after another. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member)

/-- The names that load a member at once, in the order of the names, are the offers that do, in their order. -/
theorem granted_spots {spot : Place} {q : Queue} {s : State} (shows : Shows spot q s) {l : List (Nat × Member)} {first : List Std.U32} {n : Nat}
    (few : ∀ id ∈ State.ids l, id < n) (places : ∀ id < n, entryAt first id = placeOf (openTo s) (State.ids l) id)
    (low : ∀ id < n, openTo s id = true → ∀ k, (State.ids l).findIdx? (· = id) = some k → k < 2^32-1) :
    ((List.range n).filterMap fun id => grant (asked s) (entryAt first id) id (word q.selection.lazy id)).Perm (s.spots l) := by
  have settled_ : ∀ id, s.settled id = decide (word q.selection.lazy id &&& 2^63 ≠ 0) := shows.settled
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · refine List.Pairwise.imp (R := fun a b => a.2 < b.2) (fun h e => by rw [e] at h; exact Nat.lt_irrefl _ h) ?_
    rw [List.pairwise_filterMap]
    refine List.pairwise_lt_range.imp fun {i j} lt a is b js => ?_
    unfold grant at is js
    split at is
    · split at js
      · cases is; cases js; exact lt
      · cases js
    · cases is
  · exact (State.spots_sorted s l).imp fun h e => by rw [e] at h; exact Nat.lt_irrefl _ h
  · rintro ⟨e,id⟩
    constructor
    · intro mem
      obtain ⟨i,inside,is⟩ := List.mem_filterMap.mp mem
      unfold grant at is
      split at is
      · rename_i on
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj is)
        have lt := List.mem_range.mp inside
        obtain ⟨some_,free,want⟩ := on
        have place := places i lt
        unfold placeOf at place
        cases o : openTo s i with
        | false => rw [o] at place; exact absurd place some_
        | true =>
          rw [o,ite_eq_left rfl] at place
          cases f : (State.ids l).findIdx? (· = i) with
          | none => rw [f] at place; exact absurd place some_
          | some k =>
            rw [f] at place
            have place : entryAt first i = k := place
            obtain ⟨m,at_,_,none_⟩ := find_place f
            rw [place]
            have due : s.due i = true := by
              unfold openTo asked at *
              unfold State.due
              rw [settled_]
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at o want
              rw [o.1,o.2,want.2,decide_eq_false (fun x => x free : ¬word q.selection.lazy i &&& 2^63 ≠ 0)]; rfl
            refine List.mem_filterMap.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1,?_⟩,by rw [at_]; rfl⟩
            unfold State.wanted
            rw [at_]
            simp only [due,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
            exact none_
      · cases is
    · intro mem
      obtain ⟨x,at_,rfl,want⟩ := State.spots_lt _ mem
      dsimp only at at_ want ⊢
      unfold State.wanted at want
      rw [at_] at want
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at want
      obtain ⟨due,none_⟩ := want
      have lt : x.1 < n := few _ (List.mem_map_of_mem (List.mem_of_getElem? at_))
      have f : (State.ids l).findIdx? (· = x.1) = some e := by
        rw [List.findIdx?_eq_some_iff_getElem]
        have less := (List.getElem?_eq_some_iff.mp at_)
        have below := less.1
        refine ⟨by simpa [State.ids] using less.1,by simp [State.ids,less.2],fun j lj => ?_⟩
        simp only [decide_eq_true_eq]
        intro same_
        refine none_ (List.mem_map.mpr ⟨l[j]'(by omega),?_,by simpa [State.ids] using same_⟩)
        rw [List.mem_take_iff_getElem]
        exact ⟨j,by omega,rfl⟩
      unfold State.due at due
      rw [settled_] at due
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] at due
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := due
      have o : openTo s x.1 = true := by unfold openTo; rw [a,b]; rfl
      have place := places x.1 lt
      unfold placeOf at place
      rw [o,ite_eq_left rfl,f] at place
      have place : entryAt first x.1 = e := place
      have less := low _ lt o e f
      refine List.mem_filterMap.mpr ⟨x.1,List.mem_range.mpr lt,?_⟩
      unfold grant
      rw [place,ite_eq_left ⟨by omega,d,by unfold asked; rw [a,c]; rfl⟩]

variable {F : Type} {ni : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)} {f : F} {key : Nat → List Nat} {spot : Place}

/-- **`read_libraries`** either does nothing, or reads the libraries one after another. -/
theorem read_libraries_ok (wide : System.Platform.numBits = 64) {q r : Queue} {par} {libraries : Slice Shelf} {b : Bool} {s : State}
    (indexed : ∀ x ∈ libraries.val, Indexed key ni f x.1 x.2 (spot.w.index x.1.val)) (h : read_libraries ni q par libraries f = ok (b,r)) (shows : Shows spot q s) :
    if b then Shows spot r ((libraries.val.flatMap fun x => spot.w.index x.1.val).foldl State.offer s) else r = q := by
  unfold read_libraries at h
  obtain ⟨⟨lists,starts,total⟩,entries,h⟩ := bind_ok.mp h
  obtain ⟨lists_,_,starts_⟩ := entries_ok entries
  obtain ⟨known,names_,h⟩ := bind_ok.mp h
  have names_ : q.selection.lazy.words.val.length = known.val := by
    unfold Providers.names at names_
    rw [← same names_]; simp
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; rfl
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨fits,_,h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases same h; rfl
  obtain ⟨o,first_,h⟩ := bind_ok.mp h
  cases o with
  | none => cases same h; rfl
  | some first =>
  have flat : lists.deref.val.flatMap (·.val) = shelved libraries.val := by
    rw [deref_val,List.flatMap_def,lists_,shelved,List.flatMap_def]
  obtain ⟨small,size,few,places,low⟩ := first_entries_ok (O := openTo s) (fun i b call => by
    unfold read_libraries.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool read_libraries.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call at call
    dsimp only at call
    obtain ⟨d,def_,call⟩ := bind_ok.mp call
    have def_ := is_defined_ok def_
    rw [← shows.defined] at def_
    unfold openTo
    rw [← def_]
    cases d with
    | true => cases same call; rfl
    | false =>
      obtain ⟨p,prov,call⟩ := bind_ok.mp call
      have prov := provides_ok prov
      rw [← shows.sound,← shows.provider] at prov
      rw [← same call,prov]
      cases s.provider i.val <;> rfl) first_
  rw [flat,← ids_offered] at small few places low
  have small : (shelved libraries.val).length < 2^32 := by simpa [State.ids,offered] using small
  obtain ⟨⟨fetches,lazy⟩,provide,h⟩ := bind_ok.mp h
  obtain ⟨spilled,len,gave,list⟩ := provide_all_ok wide (M := memberAt (shelved libraries.val)) (W := asked s) (fun e m call => member_ok wide lists_ starts_ small call) (fun id b call => by
    have := referenced_ok call
    rw [this,← shows.defined,← shows.needed]; rfl) provide
  rw [deref_val] at gave list
  rw [names_] at gave list
  have dealt := dealt_ok shows (l := offered libraries.val) few places low (M := memberAt (shelved libraries.val)) (fun k x at_ => by
    unfold offered at at_
    rw [List.getElem?_map] at at_
    obtain ⟨y,there,rfl⟩ := Option.map_eq_some_iff.mp at_
    unfold memberAt; rw [there]; rfl) names_ spilled len gave
  obtain ⟨⟨s2,back⟩,lent,h⟩ := bind_ok.mp h
  cases same lent
  obtain ⟨s3,sort,h⟩ := bind_ok.mp h
  -- The fetches in their order.
  have order := ParLaws.order_nat (xs := fetches.slice.val) fetchKey fun a _ b _ => fetchKey_ok wide a b
  obtain ⟨out,run,perm,le⟩ := ParLaws.unstable_ok (s := fetches.slice) order
  have sort : s3 = out := by
    unfold bald_par.Par.sort_unstable at sort
    exact (same (run.symm.trans sort)).symm
  subst sort
  have sorted : s3.val.map numbers = s.spots (offered libraries.val) := by
    have p : (s3.val.map numbers).Perm (s.spots (offered libraries.val)) := by
      refine (perm.map numbers).trans ?_
      rw [show fetches.slice.val.map numbers = fetches.val.map numbers from rfl,list]
      exact granted_spots shows few places low
    have us : ∀ x ∈ s3.val.map numbers, x.2 < 2^64 := fun x mem => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
      have := y.2.hBounds; simpa [numbers,UScalarTy.numBits,wide] using this
    refine List.Perm.eq_of_pairwise (le := fun a b => a.1*2^64+a.2 ≤ b.1*2^64+b.2) (fun a b ma mb x y => ?_) ?_ ?_ p
    · have := us a ma
      have := us b (p.mem_iff.mpr mb)
      exact Prod.ext (by omega) (by omega)
    · rw [List.pairwise_map]
      refine le.imp fun {a b} h => ?_
      simp only [decide_eq_false_iff_not] at h
      unfold fetchKey at h
      unfold numbers
      dsimp only; omega
    · refine (State.spots_sorted s _).imp_of_mem fun {a b} ma _ h => ?_
      have := us a (p.mem_iff.mpr ma)
      omega
  obtain ⟨q1,queue,h⟩ := bind_ok.mp h
  cases same h
  rw [ite_eq_left rfl]
  -- All names are as the libraries leave them, and the members come behind.
  have firsts_ := offered_first indexed
  generalize idx : (libraries.val.flatMap fun x => spot.w.index x.1.val) = l at firsts_
  have members_ : ∀ id, decide (id ∈ (s.fetches l).map (·.1)) = decide (id ∈ (s.fetches (offered libraries.val)).map (·.1)) := fun id => by
    have : ∀ x, x ∈ s.fetches l ↔ x ∈ s.fetches (offered libraries.val) := fun x => by rw [State.fetches_mem,State.fetches_mem,firsts_]
    simp only [List.mem_map,this]
  have named := shows.relisted (p := lazy) (provider := fun id => if s.defined id = false ∧ s.provider id = none then (State.first l id).map (·.2) else s.provider id)
    (settled := fun id => s.settled id || decide (id ∈ (s.fetches l).map (·.1))) (fun id => by rw [firsts_]; exact (dealt.offers id).symm)
    (fun id => by rw [members_]; exact (dealt.settled id).symm) dealt.sound
  have whole : queued (l.foldl State.offer s) s.queue = {s with
      provider := fun id => if s.defined id = false ∧ s.provider id = none then (State.first l id).map (·.2) else s.provider id
      settled := fun id => s.settled id || decide (id ∈ (s.fetches l).map (·.1))} := by rw [State.offers_eq]; rfl
  rw [← whole] at named
  have := queue_fetches_ok wide indexed small (by rw [deref_val]; exact starts_) queue (s := s) (u := l.foldl State.offer s) (by rw [deref_val]; exact sorted) named
  rw [idx] at this
  exact this
#print axioms read_libraries_ok

end PeQueueRust

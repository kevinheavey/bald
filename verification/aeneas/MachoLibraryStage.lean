import MachoDylibReach
import MachoDylibHomes
import MachoDylibLeave
import MachoLinkBaldLibraries

/-! From the libraries that a link asks for to those that the image loads. -/
open Aeneas Aeneas.Std Result
open MachoLink.Libraries (Row Import Softened joined final stays idle spared goes spread)
open bald_macho_dylib_plan
open MachoDylibCombine (step got useOf rowOf rows plain requests Merges)
open MachoDylibSpread (Passes Weakened Alike weakAs)
open MachoDylibUses (From Spare lifted)
open MachoDylibHomes (released)
open MachoDylibKeep (survivors)
open IteratorStream (Reads)
namespace MachoLibraryStage
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {T0 J : Type} {inst : core.iter.traits.collect.IntoIterator T0 bald_macho_names.NameId J}

open Classical in
/-- Where a name comes from, by its library's place. -/
noncomputable def origin (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (count : Std.Usize) (title : bald_macho_names.NameId) : Option Nat :=
  if h : ∃ k, From ordinals count title k then some h.choose else none

theorem from_one {ordinals count title j k} (a : From ordinals count title j) (b : From ordinals count title k) : j = k := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := b
  rw [hx] at hy
  rw [Option.some.inj (got hy)]

theorem origin_is {ordinals count title k} : origin ordinals count title = some k ↔ From ordinals count title k := by
  unfold origin
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun f => congrArg some (from_one h.choose_spec f)⟩
  · rename_i h
    exact ⟨fun e => (by cases e),fun f => absurd ⟨k,f⟩ h⟩

open Classical in
/-- What the names that a link imports mean for its libraries. -/
noncomputable def importsOf (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (spares : bald_macho_name_map.NameSet) (count : Std.Usize)
    (xs : List bald_macho_names.NameId) : List Import := xs.filterMap fun n => (origin ordinals count n).map fun k => (k,decide (Spare spares n))

theorem mem_imports {ordinals spares count xs k b} : (k,b) ∈ importsOf ordinals spares count xs ↔
    ∃ n ∈ xs, From ordinals count n k ∧ (b = true ↔ Spare spares n) := by
  classical
  unfold importsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨j,o,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨n,hn,origin_is.mp o,by simp⟩
  · rintro ⟨n,hn,f,s⟩
    refine ⟨n,hn,by rw [origin_is.mpr f]; simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]; rw [Bool.eq_iff_iff,decide_eq_true_iff]; exact s.symm⟩

theorem idle_is {ordinals spares count xs k} : idle (importsOf ordinals spares count xs) k = true ↔ ¬ ∃ n ∈ xs, From ordinals count n k := by
  classical
  unfold idle
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨⟨j,b⟩,h,e⟩
    obtain rfl : j = k := by simpa using e
    obtain ⟨n,hn,f,_⟩ := mem_imports.mp h
    exact ⟨n,hn,f⟩
  · rintro ⟨n,hn,f⟩
    exact ⟨(k,decide (Spare spares n)),mem_imports.mpr ⟨n,hn,f,by simp⟩,by simp⟩

theorem spared_is {ordinals spares count xs k} : spared (importsOf ordinals spares count xs) k = true ↔
    (∃ n ∈ xs, From ordinals count n k) ∧ ∀ n ∈ xs, From ordinals count n k → Spare spares n := by
  classical
  unfold spared
  rw [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,idle_is,not_not,List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun all n hn f => ?_,fun all p hp => ?_⟩
  · have := all (k,decide (Spare spares n)) (by rw [List.mem_filter]; exact ⟨mem_imports.mpr ⟨n,hn,f,by simp⟩,by simp⟩)
    simpa using this
  · obtain ⟨j,b⟩ := p
    rw [List.mem_filter] at hp
    obtain rfl : j = k := by simpa using hp.2
    obtain ⟨n,hn,f,s⟩ := mem_imports.mp hp.1
    exact s.mpr (all n hn f)

theorem whole {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by unfold alloc.vec.Vec.deref; exact Slice.from_val _ _

theorem rows_at {d : List bald_macho_dylib.MachoDylib} {u : List bald_macho_core.DylibUse} {k : Nat} {r : Row} :
    (rows d u)[k]? = some r ↔ ∃ x y, d[k]? = some x ∧ u[k]? = some y ∧ r = rowOf x y := by
  unfold rows
  rw [List.getElem?_zipWith]
  cases d[k]? <;> cases u[k]? <;> simp [eq_comm]

theorem places_length : ∀ (d : List Bool) (n : Nat), (MachoDylibKeep.places d n).length = d.length
  | [], _ => rfl
  | true :: d, n => by simp [MachoDylibKeep.places,places_length d n]
  | false :: d, n => by simp [MachoDylibKeep.places,places_length d (n+1)]

/-- Leaving out marked rows, whatever happens to the others. -/
theorem survivors_filter {α β} (p : α × Nat → Bool) (f : α × Nat → β) : ∀ (l : List α) (g : List Bool) (n : Nat), g.length = l.length →
    (∀ (k : Nat) x, l[k]? = some x → g[k]? = some (p (x,n+k))) → survivors ((l.zipIdx n).map f) g = ((l.zipIdx n).filter fun x => !p x).map f
  | [], g, n, _, _ => by cases g <;> rfl
  | x :: l, [], n, h, _ => by simp at h
  | x :: l, b :: g, n, h, all => by
    have b_ : b = p (x,n) := by simpa using all 0 x rfl
    have rest := survivors_filter p f l g (n+1) (by simpa using h) (fun k y hy => by
      have := all (k+1) y (by simpa using hy)
      rw [show n+1+k = n+(k+1) by omega]; simpa using this)
    rw [List.zipIdx_cons,List.map_cons,List.filter_cons,← b_]
    cases b with
    | true => simpa [survivors] using rest
    | false => simpa [survivors] using rest

/-- What `plan_with_previous`, `unused`, `weaken_optional`, `fulfil_previous` and `strip` do with the list. -/
structure Steps (d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib) (u0 : Slice bald_macho_core.DylibUse) (imports : T0) (inst : core.iter.traits.collect.IntoIterator T0 bald_macho_names.NameId J)
    (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (spares : bald_macho_name_map.NameSet) (previous : Slice bald_macho_types.PreviousDylib)
    (imported : bald_macho_name_map.NameSet) (names : bald_macho_names.NameTable) (collect : Bool)
    (places : alloc.vec.Vec (Option Std.Usize)) (d3 : alloc.vec.Vec bald_macho_dylib.MachoDylib) (u3 : alloc.vec.Vec bald_macho_core.DylibUse) : Prop where
  run : ∃ pre c, combine d0 u0 pre = ok c ∧
    ∃ u1, (match c.canonical with | some p => spread_weak (alloc.vec.Vec.deref c.uses) u0 (alloc.vec.Vec.deref p) | none => ok (alloc.vec.Vec.deref c.uses)) = ok u1 ∧
    ∃ idle_, unused inst (alloc.vec.Vec.len c.dylibs) imports ordinals = ok idle_ ∧
    ∃ u2, weaken_optional inst u1 imports ordinals spares = ok u2 ∧
    ∃ u4, fulfil previous imported ordinals names u2 = ok u4 ∧
    ∃ g, leaving (alloc.vec.Vec.deref idle_) collect (alloc.vec.Vec.deref c.dylibs) u4 = ok g ∧ renumber (alloc.vec.Vec.deref g) = ok places ∧
    ∃ w, remove c.dylibs ⟨u4⟩ (alloc.vec.Vec.deref g) = ok (w,d3,u3)

/-- What the list of older homes says, by the places of both libraries. `imported` has only names that the link imports. -/
structure Homes (xs : List bald_macho_names.NameId) (previous : List bald_macho_types.PreviousDylib) (imported : bald_macho_name_map.NameSet) (count : Nat) : Prop where
  imported : ∀ n, bald_macho_name_map.NameSet.contains imported n = ok true → n ∈ xs
  inside : ∀ e ∈ previous, e.provider.val < count
  few : count < 2^63

theorem names_at {l : List Row} {k : Nat} {r : Row} (h : l[k]? = some r) : (MachoLink.Libraries.names l)[k]? = some r.name := by
  simp [MachoLink.Libraries.names,h]

theorem idx_at {l : List Row} (distinct : (MachoLink.Libraries.names l).Nodup) {k : Nat} {r : Row} (h : l[k]? = some r) : (MachoLink.Libraries.names l).idxOf r.name = k := by
  obtain ⟨less,e⟩ := List.getElem?_eq_some_iff.mp (names_at h)
  rw [← e]; exact distinct.idxOf_getElem _ _

theorem name_at {l : List Row} {r : Row} {t : String} (h : l[(MachoLink.Libraries.names l).idxOf t]? = some r) : r.name = t := by
  obtain ⟨less,e⟩ := List.getElem?_eq_some_iff.mp (names_at h)
  rw [← e]; exact List.getElem_idxOf less

/-- The request that a library's place among the inputs has. -/
theorem request_of {d0 : List bald_macho_dylib.MachoDylib} {u0 : List bald_macho_core.DylibUse} {n : Nat} {r : Row} (h : (requests d0 u0)[n]? = some r) :
    n < d0.length ∧ ∃ x, d0[n]? = some x ∧ r = rowOf x ((u0[n]?).getD plain) := by
  unfold requests at h
  rw [List.getElem?_mapIdx] at h
  obtain ⟨x,x_,e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(List.getElem?_eq_some_iff.mp x_).1,x,x_,e.symm⟩

theorem softened_asked {rs : List Row} {t : String} (h : Softened rs t) : ∃ r ∈ rs, r.use.weak = true := by
  induction h with
  | own there weak => exact MachoLink.Libraries.weak_joined there weak
  | passed _ _ _ _ _ ih => exact ih

/-- **Bald spreads weakness as Apple's linkers do.** -/
theorem spread_rows (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} {pre c u1} (combined : combine d0 u0 pre = ok c)
    (went : (match c.canonical with | some p => spread_weak (alloc.vec.Vec.deref c.uses) u0 (alloc.vec.Vec.deref p) | none => ok (alloc.vec.Vec.deref c.uses)) = ok u1) :
    c.dylibs.val.length = u1.val.length ∧ rows c.dylibs.val u1.val = spread (requests d0.val u0.val) := by
  classical
  obtain ⟨same,list,some_,places⟩ := MachoDylibCombine.combine_is merges combined
  have distinct := MachoLink.Libraries.joined_distinct (requests d0.val u0.val)
  have row_of : ∀ {k : Nat} {u}, c.uses.val[k]? = some u → ∃ x, c.dylibs.val[k]? = some x ∧ (joined (requests d0.val u0.val))[k]? = some (rowOf x u) := by
    intro k u h
    have less := (List.getElem?_eq_some_iff.mp h).1
    have x_ : c.dylibs.val[k]? = some c.dylibs.val[k] := List.getElem?_eq_getElem (by omega)
    exact ⟨_,x_,by rw [← list]; exact rows_at.mpr ⟨_,_,x_,h,rfl⟩⟩
  have key : c.uses.val.length = u1.val.length ∧ ∀ (k : Nat) u v r, c.uses.val[k]? = some u → u1.val[k]? = some v → (joined (requests d0.val u0.val))[k]? = some r →
      weakAs u v.weak = v ∧ (v.weak = true ↔ Softened (requests d0.val u0.val) r.name) := by
    cases e : c.canonical with
    | none =>
      rw [e] at went some_
      have went := got went
      have e1 : u1.val = c.uses.val := by rw [← went,whole]
      refine ⟨by rw [e1],fun k u v r u_ v_ r_ => ?_⟩
      rw [e1,u_] at v_
      obtain rfl := Option.some.inj v_
      refine ⟨rfl,?_⟩
      obtain ⟨x,_,row⟩ := row_of u_
      rw [row] at r_
      obtain rfl := Option.some.inj r_
      constructor
      · exact fun w => .own (List.mem_of_getElem? row) w
      · intro h
        generalize title : (rowOf x u).name = t at h
        cases h with
        | @own r' there w =>
          obtain ⟨j,j_⟩ := List.mem_iff_getElem?.mp there
          have a := idx_at distinct row
          have b := idx_at distinct j_
          rw [title] at a
          obtain rfl : k = j := by rw [← a,← b]
          rw [row] at j_
          rw [← Option.some.inj j_] at w
          exact w
        | @passed r' s' q there implicit parent from_ weak =>
          exfalso
          have asked (f : bald_macho_core.DylibUse → Bool) (g : Row → Bool) (is : ∀ x u, g (rowOf x u) = f u) (blank : f plain = false) {r : Row}
              (h : r ∈ requests d0.val u0.val) (yes : g r = true) : u0.val.any f = true := by
            obtain ⟨n,n_⟩ := List.mem_iff_getElem?.mp h
            obtain ⟨_,x,_,rfl⟩ := request_of n_
            rw [is] at yes
            cases o : u0.val[n]? with
            | none => rw [o] at yes; simp only [Option.getD_none] at yes; rw [blank] at yes; cases yes
            | some u => rw [o] at yes; exact List.any_eq_true.mpr ⟨u,List.mem_of_getElem? o,yes⟩
          obtain ⟨r2,there2,weak2⟩ := softened_asked weak
          have a := asked (·.reexport_parent.isSome) (·.use.parent.isSome) (fun x u => by simp [rowOf,useOf]) rfl there (by simp [parent])
          have b := asked (·.weak) (·.use.weak) (fun x u => by simp [rowOf,useOf]) rfl there2 weak2
          rw [a,b] at some_
          simp at some_
    | some p =>
      rw [e] at went
      have places := places p e
      obtain ⟨⟨long,alike⟩,weak⟩ := MachoDylibSpread.spread_is went
      have all := MachoDylibReach.spread_all went
      simp only [whole] at long alike weak all
      have size : p.val.length = d0.val.length := by have := congrArg List.length places; simpa [requests] using this
      -- What the table of places says.
      have place : ∀ {n : Nat} {r : Row}, (requests d0.val u0.val)[n]? = some r →
          (p.val[n]?).map (·.val) = some ((MachoLink.Libraries.names (joined (requests d0.val u0.val))).idxOf r.name) := by
        intro n r h
        have := congrArg (·[n]?) places
        simpa only [List.getElem?_map,h,Option.map_some] using this
      have down : ∀ k, Weakened u0.val p.val c.uses.val k → ∀ r, (joined (requests d0.val u0.val))[k]? = some r → Softened (requests d0.val u0.val) r.name := by
        intro k h
        induction h with
        | own h w =>
          intro r r_
          obtain ⟨x,_,row⟩ := row_of h
          rw [row] at r_
          obtain rfl := Option.some.inj r_
          exact .own (List.mem_of_getElem? row) w
        | @passed a b _ edge ih =>
          intro r r_
          obtain ⟨n,u,q,less,u_,auto,parent,a_,b_⟩ := edge
          have n_ : (requests d0.val u0.val)[n]? = some (rowOf (d0.val[n]'(size ▸ less)) u) := by
            simp [requests,List.getElem?_mapIdx,u_,size ▸ less]
          obtain ⟨pa,pa_,_⟩ := Option.map_eq_some_iff.mp a_
          have q_ : q.val < d0.val.length := size ▸ (List.getElem?_eq_some_iff.mp pa_).1
          have s_ : (requests d0.val u0.val)[q.val]? = some (rowOf d0.val[q.val] ((u0.val[q.val]?).getD plain)) := by
            simp [requests,List.getElem?_mapIdx,q_]
          have a' := (place s_).symm.trans a_
          have b' := (place n_).symm.trans b_
          have title : r.name = _ := name_at (by rw [Option.some.inj b']; exact r_)
          have inside : _ ∈ MachoLink.Libraries.names (joined (requests d0.val u0.val)) := MachoLink.Libraries.mem_joined (List.mem_of_getElem? s_)
          have wide := List.idxOf_lt_length_of_mem inside
          rw [Option.some.inj a'] at wide
          have wide : a < (joined (requests d0.val u0.val)).length := by simpa [MachoLink.Libraries.names] using wide
          have first := ih _ (List.getElem?_eq_getElem wide)
          have title2 : _ = _ := name_at (r := (joined (requests d0.val u0.val))[a]) (by rw [Option.some.inj a']; exact List.getElem?_eq_getElem wide)
          rw [title2] at first
          rw [title]
          exact .passed (List.mem_of_getElem? n_) (by simp [rowOf,useOf,auto]) (by simp [rowOf,useOf,parent]) s_ first
      have up : ∀ t, Softened (requests d0.val u0.val) t → Weakened u0.val p.val c.uses.val ((MachoLink.Libraries.names (joined (requests d0.val u0.val))).idxOf t) := by
        intro t h
        induction h with
        | own there w =>
          obtain ⟨j,j_⟩ := List.mem_iff_getElem?.mp there
          rw [idx_at distinct j_]
          obtain ⟨x,u,_,u_,is⟩ := rows_at.mp (by rw [list]; exact j_)
          rw [is] at w
          exact .own u_ w
        | @passed r s q there implicit parent from_ _ ih =>
          obtain ⟨n,n_⟩ := List.mem_iff_getElem?.mp there
          obtain ⟨less,x,_,rfl⟩ := request_of n_
          cases o : u0.val[n]? with
          | none => rw [o] at implicit; cases implicit
          | some u =>
            rw [o] at implicit parent n_
            obtain ⟨q',q'_,rfl⟩ := Option.map_eq_some_iff.mp (show u.reexport_parent.map (·.val) = some q from parent)
            exact .passed ih ⟨n,u,q',size ▸ less,o,implicit,q'_,place from_,place n_⟩
      refine ⟨long,fun k u v r u_ v_ r_ => ⟨(alike k u v u_ v_).1,fun w => down k (weak k v v_ w) r r_,fun h => ?_⟩⟩
      obtain ⟨v',v'_,w⟩ := all _ (up _ h)
      rw [idx_at distinct r_,v_] at v'_
      rw [Option.some.inj v'_]; exact w
  obtain ⟨long,each_⟩ := key
  refine ⟨same.trans long,?_⟩
  apply List.ext_getElem?
  intro k
  unfold spread
  rw [List.getElem?_map]
  cases h : (joined (requests d0.val u0.val))[k]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    have size := congrArg List.length list
    rw [rows,List.length_zipWith] at size
    refine List.getElem?_eq_none_iff.mpr ?_
    rw [rows,List.length_zipWith]; omega
  | some r =>
    obtain ⟨x,u,x_,u_,is⟩ := rows_at.mp (by rw [list]; exact h)
    have less := (List.getElem?_eq_some_iff.mp u_).1
    have v_ : u1.val[k]? = some u1.val[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨a,b⟩ := each_ k u _ r u_ v_ h
    rw [rows_at.mpr ⟨x,_,x_,v_,rfl⟩,is]
    have b : decide (Softened (requests d0.val u0.val) (rowOf x u).name) = u1.val[k].weak := by
      rw [Bool.eq_iff_iff,decide_eq_true_iff,b,is]
    simp only [Option.map_some,b]
    rw [← a]; rfl

/-- **The list in the image**: requests are joined, libraries that can be missing are weak, and those that nobody needs are left out. -/
theorem list_is (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {ordinals spares previous imported names collect places d3 u3} (steps : Steps d0 u0 imports inst ordinals spares previous imported names collect places d3 u3)
    (homes : Homes xs previous.val imported (spread (requests d0.val u0.val)).length) : ∃ (count : Std.Usize) (gone : Nat → Bool),
      count.val = (spread (requests d0.val u0.val)).length ∧
      rows d3.val u3.val = final collect (importsOf ordinals spares count xs) gone (spread (requests d0.val u0.val)) ∧
      (∀ k, gone k = true → ∃ e ∈ previous.val, e.parent.val = k ∧ idle (importsOf ordinals spares count xs) e.provider.val = false) ∧
      ∀ (j : Nat) (n : Std.Usize), places.val[j]? = some (some n) → ∃ r z, (spread (requests d0.val u0.val))[j]? = some r ∧ (rows d3.val u3.val)[n.val]? = some z ∧
        z.name = r.name := by
  obtain ⟨pre,c,combined,u1,went,idle_,idle1,u2,weakened,u4,moved,g,leave,placed,w,removed⟩ := steps.run
  obtain ⟨same,list⟩ := spread_rows merges combined went
  have m_ : c.dylibs.val.length = (spread (requests d0.val u0.val)).length := by
    rw [← list,rows,List.length_zipWith]; omega
  have count : Slice.len u1 = alloc.vec.Vec.len c.dylibs := UScalar.eq_of_val_eq (by simp [same])
  obtain ⟨long,lifted_⟩ := MachoDylibUses.weaken_is into reads weakened
  rw [count] at lifted_
  have unused_ := MachoDylibUses.unused_is into reads idle1
  have count_ : (alloc.vec.Vec.len c.dylibs).val = (spread (requests d0.val u0.val)).length := by simpa using m_
  obtain ⟨long4,moved_⟩ := MachoDylibHomes.fulfil_is (count := alloc.vec.Vec.len c.dylibs) (by rw [count_]; exact homes.inside) (by rw [count_]; exact homes.few) moved
  have pick : ∀ k : Nat, ∃ b, (u2.val[k]? = none → b = false) ∧ ∀ u, u2.val[k]? = some u → u4.val[k]? = some (released u b) ∧ (b = true → ∃ e ∈ previous.val, e.parent.val = k ∧
      idle (importsOf ordinals spares (alloc.vec.Vec.len c.dylibs) xs) e.provider.val = false) := by
    intro k
    cases h : u2.val[k]? with
    | none => exact ⟨false,fun _ => rfl,fun u no => by cases no⟩
    | some u =>
      obtain ⟨b,now,why⟩ := moved_ k u h
      refine ⟨b,by simp,fun v e => ?_⟩
      obtain rfl := Option.some.inj e
      refine ⟨now,fun t => ?_⟩
      obtain ⟨x,hx,parent,n,there,from_⟩ := why t
      refine ⟨x,hx,parent,?_⟩
      rw [← Bool.not_eq_true,idle_is,not_not]
      exact ⟨n,homes.imported n there,from_⟩
  choose gone gone_ using pick
  obtain ⟨size,left⟩ := MachoDylibLeave.leaving_is leave
  have same2 : c.dylibs.val.length = u4.val.length := by rw [long4,long,same]
  obtain ⟨stay,_⟩ := MachoDylibLeave.remove_is (u := ⟨u4⟩) same2 removed
  simp only [whole] at size left
  let imps := importsOf ordinals spares (alloc.vec.Vec.len c.dylibs) xs
  have at_ : ∀ (k : Nat) r, (spread (requests d0.val u0.val))[k]? = some r → ∃ x v b, c.dylibs.val[k]? = some x ∧ u4.val[k]? = some v ∧ r = rowOf x b ∧
      rowOf x v = (r.settled (spared imps k)).released (gone k) := by
    intro k r h
    obtain ⟨x,u,x_,u_,is⟩ := rows_at.mp (by rw [list]; exact h)
    obtain ⟨b,v_,when_⟩ := lifted_ k u u_
    refine ⟨x,_,u,x_,((gone_ k).2 _ v_).1,is,?_⟩
    have b_ : b = (!u.weak && spared imps k) := by
      rw [Bool.eq_iff_iff,when_,Bool.and_eq_true,Bool.not_eq_true',spared_is]
    rw [is,b_]
    rfl
  have all : rows c.dylibs.val u4.val = ((spread (requests d0.val u0.val)).zipIdx).map fun x => (x.1.settled (spared imps x.2)).released (gone x.2) := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map,List.getElem?_zipIdx]
    cases h : (spread (requests d0.val u0.val))[k]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      refine List.getElem?_eq_none_iff.mpr ?_
      rw [rows,List.length_zipWith]; omega
    | some r =>
      obtain ⟨x,v,_,x_,v_,_,is⟩ := at_ k r h
      rw [rows_at.mpr ⟨x,v,x_,v_,rfl⟩,is]; simp
  refine ⟨alloc.vec.Vec.len c.dylibs,gone,count_,?_,?_,?_⟩
  rotate_left
  · intro k t
    cases h : u2.val[k]? with
    | none => rw [(gone_ k).1 h] at t; cases t
    | some u => exact ((gone_ k).2 u h).2 t
  · intro j n h
    have wide : (rows c.dylibs.val u4.val).length ≤ Std.Usize.max := by
      rw [rows,List.length_zipWith]; have := c.dylibs.property; omega
    have long2 : (rows c.dylibs.val u4.val).length = g.val.length := by rw [size,rows,List.length_zipWith]; omega
    obtain ⟨r,p,kept,numbers,put⟩ := MachoDylibKeep.aligned (alloc.vec.Vec.from (rows c.dylibs.val u4.val) wide) (alloc.vec.Vec.deref g) (by
      rw [whole]; simpa using long2)
    obtain ⟨r2,kept2,is⟩ := MachoDylibKeep.keep_exact (alloc.vec.Vec.from (rows c.dylibs.val u4.val) wide) (alloc.vec.Vec.deref g)
    rw [kept2] at kept
    obtain rfl := got kept
    rw [placed] at numbers
    obtain rfl := got numbers
    have j_ : j < g.val.length := by
      obtain ⟨p2,again,is2⟩ := MachoDylibKeep.renumber_exact (alloc.vec.Vec.deref g)
      rw [placed] at again
      obtain rfl := got again
      have := congrArg List.length is2
      rw [List.length_map,places_length,whole] at this
      rw [← this]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨q,q_,_,leads⟩ := put j (by simpa [long2] using j_)
    rw [h] at q_
    obtain rfl := Option.some.inj q_
    have := leads n rfl
    have here : j < (spread (requests d0.val u0.val)).length := by omega
    obtain ⟨x,v,_,x_,v_,_,settled⟩ := at_ j _ (List.getElem?_eq_getElem here)
    refine ⟨_,((spread (requests d0.val u0.val))[j].settled (spared imps j)).released (gone j),List.getElem?_eq_getElem here,?_,rfl⟩
    · rw [stay,← settled]
      rw [is] at this
      simp only [alloc.vec.Vec.from_val] at this
      refine Eq.trans this ?_
      have e := rows_at.mpr ⟨x,v,x_,v_,rfl⟩
      rw [← List.getElem?_eq_getElem]
      exact e
  rw [stay,whole]
  show survivors (rows c.dylibs.val u4.val) g.val = _
  rw [all,survivors_filter (fun x => idle imps x.2 && goes collect (x.1.released (gone x.2))) _ _ _ 0 (by rw [size]; exact m_)]
  · rfl
  · intro k r h
    obtain ⟨x,v,b,x_,v_,is,settled⟩ := at_ k r h
    rw [left k x x_,v_]
    have idle_ : decide (k ∈ idle_.val.map (·.val)) = idle imps k := by
      rw [Bool.eq_iff_iff,decide_eq_true_iff,unused_ k,idle_is]
      exact and_iff_right (by have := (List.getElem?_eq_some_iff.mp x_).1; simpa using this)
    rw [idle_]
    simp only [Option.getD_some,settled,Nat.zero_add]
    rfl

/-- **The libraries of the image are the ones that the command asks for.** `deps` is what the header's proof gives for the list that the writer gets. `older` says that
the list of older homes is the one of the libraries' stubs. -/
theorem libraries_right (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse}
    {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {l : MachoLink.Meaning.Link} {x : MachoLink.Meaning.Seen} {ordinals spares previous imported names places d3 u3}
    (steps : Steps d0 u0 imports inst ordinals spares previous imported names l.job.options.collectLibraries places d3 u3)
    (homes : Homes xs previous.val imported (spread (requests d0.val u0.val)).length)
    (lists : MachoLink.Libraries.Lists (spread (requests d0.val u0.val)) l.job.linked.toList) (deps : x.view.dependencies.toList = (rows d3.val u3.val).map Row.dependency)
    (older : ∀ e ∈ previous.val, ∀ (r s : Row) y, (spread (requests d0.val u0.val))[e.parent.val]? = some r → (spread (requests d0.val u0.val))[e.provider.val]? = some s →
      y ∈ l.job.linked.toList → r.Is y → MachoLink.Libraries.spelled s.name ∈ y.older)
    (used : ∀ (count : Std.Usize) (gone : Nat → Bool), count.val = (spread (requests d0.val u0.val)).length →
      MachoLink.Libraries.Imported l.job.options.collectLibraries (importsOf ordinals spares count xs) gone (spread (requests d0.val u0.val)) l x) : l.Libraries x := by
  obtain ⟨count,gone,count_,list,moved,_⟩ := list_is merges into reads steps homes
  have u := used count gone count_
  refine MachoLink.Libraries.right lists (by rw [deps,list]) ⟨u,fun k r y t r_ hy is => ?_⟩
  obtain ⟨e,he,rfl,busy⟩ := moved k t
  have s_ : (spread (requests d0.val u0.val))[e.provider.val]? = some ((spread (requests d0.val u0.val))[e.provider.val]'(homes.inside e he)) :=
    List.getElem?_eq_getElem (homes.inside e he)
  exact ⟨_,_,s_,busy,older e he r _ y r_ s_ hy is⟩

/-- **Where a library of the command is in the image** (`Assigned.Written.libraries`): at the place that `renumber` gives the row which stands for it. -/
theorem places_right (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse}
    {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {l : MachoLink.Meaning.Link} {x : MachoLink.Meaning.Seen} {ordinals spares previous imported names places d3 u3}
    (steps : Steps d0 u0 imports inst ordinals spares previous imported names l.job.options.collectLibraries places d3 u3)
    (homes : Homes xs previous.val imported (spread (requests d0.val u0.val)).length)
    (deps : x.view.dependencies.toList = (rows d3.val u3.val).map Row.dependency) {library : Nat → Option Nat}
    (stand : ∀ k n, library k = some n → ∃ (j : Nat) (r : Row) (y : MachoLink.Linked) (p : Std.Usize), l.job.linked[k]? = some y ∧
      (spread (requests d0.val u0.val))[j]? = some r ∧ r.Is y ∧ places.val[j]? = some (some p) ∧ p.val = n) :
    ∀ k n, library k = some n → ∃ (y : MachoLink.Linked) (d : MachoLink.Dependency), l.job.linked[k]? = some y ∧ x.view.dependencies[n]? = some d ∧
      d.installName = y.library.installName := by
  intro k n h
  obtain ⟨j,r,y,p,y_,r_,is,put,rfl⟩ := stand k n h
  obtain ⟨_,_,_,_,_,leads⟩ := list_is merges into reads steps homes
  obtain ⟨r2,z,r2_,z_,same⟩ := leads j p put
  obtain rfl := Option.some.inj (r_.symm.trans r2_)
  refine ⟨y,z.dependency,y_,?_,?_⟩
  · rw [← Array.getElem?_toList,deps,List.getElem?_map,z_]; rfl
  · rw [is.name,← same]; rfl

#print axioms spread_rows
#print axioms list_is
#print axioms libraries_right
#print axioms places_right

end MachoLibraryStage

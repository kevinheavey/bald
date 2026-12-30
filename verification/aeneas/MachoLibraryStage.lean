import MachoDylibSpread
import MachoDylibLeave
import MachoLinkBaldLibraries

/-! From the libraries that a link asks for to those that the image loads. -/
open Aeneas Aeneas.Std Result
open MachoLink.Libraries (Row Import joined final stays idle spared goes)
open bald_macho_dylib_plan
open MachoDylibCombine (step got useOf rowOf rows plain requests Merges)
open MachoDylibSpread (Passes Weakened Alike weakAs)
open MachoDylibUses (From Spare lifted)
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

/-- What `plan_with_previous`, `unused`, `weaken_optional` and `strip` do with the list. -/
structure Steps (d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib) (u0 : Slice bald_macho_core.DylibUse) (imports : T0) (inst : core.iter.traits.collect.IntoIterator T0 bald_macho_names.NameId J)
    (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (spares : bald_macho_name_map.NameSet) (collect : Bool)
    (places : alloc.vec.Vec (Option Std.Usize)) (d3 : alloc.vec.Vec bald_macho_dylib.MachoDylib) (u3 : alloc.vec.Vec bald_macho_core.DylibUse) : Prop where
  run : ∃ c, combine d0 u0 false = ok c ∧
    ∃ u1, (match c.canonical with | some p => spread_weak (alloc.vec.Vec.deref c.uses) u0 (alloc.vec.Vec.deref p) | none => ok (alloc.vec.Vec.deref c.uses)) = ok u1 ∧
    ∃ idle_, unused inst (alloc.vec.Vec.len c.dylibs) imports ordinals = ok idle_ ∧
    ∃ u2, weaken_optional inst u1 imports ordinals spares = ok u2 ∧
    ∃ g, leaving (alloc.vec.Vec.deref idle_) collect (alloc.vec.Vec.deref c.dylibs) u2 = ok g ∧ renumber (alloc.vec.Vec.deref g) = ok places ∧
    ∃ w, remove c.dylibs ⟨u2⟩ (alloc.vec.Vec.deref g) = ok (w,d3,u3)

/-- No weak library passes another one on. Bald makes that one weak too, which the claim doesn't allow. -/
def Alone (d0 : List bald_macho_dylib.MachoDylib) (u0 : List bald_macho_core.DylibUse) : Prop :=
  ∀ r ∈ requests d0 u0, ∀ p ∈ r.use.parent, r.use.implicit = true → ∀ q, (requests d0 u0)[p]? = some q → ∀ j ∈ joined (requests d0 u0), j.name = q.name → j.use.weak = false

/-- **The list in the image**: requests are joined, libraries that can be missing are weak, and those that nobody needs are left out. -/
theorem list_is (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} (alone : Alone d0.val u0.val) {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {ordinals spares collect places d3 u3} (steps : Steps d0 u0 imports inst ordinals spares collect places d3 u3) : ∃ count : Std.Usize,
      count.val = (joined (requests d0.val u0.val)).length ∧
      rows d3.val u3.val = final collect (importsOf ordinals spares count xs) (joined (requests d0.val u0.val)) ∧
      ∀ (j : Nat) (n : Std.Usize), places.val[j]? = some (some n) → ∃ r z, (joined (requests d0.val u0.val))[j]? = some r ∧ (rows d3.val u3.val)[n.val]? = some z ∧
        z.name = r.name := by
  obtain ⟨c,combined,u1,spread,idle_,idle1,u2,weakened,g,leave,placed,w,removed⟩ := steps.run
  obtain ⟨same,list,_,places⟩ := MachoDylibCombine.combine_is merges combined
  have u1_ : u1.val = c.uses.val := by
    cases e : c.canonical with
    | none => rw [e] at spread; rw [← got spread,whole]
    | some p =>
      rw [e] at spread
      have places := places p e
      obtain ⟨⟨long,alike⟩,weak⟩ := MachoDylibSpread.spread_is spread
      simp only [whole] at long alike weak
      have own : ∀ k, Weakened u0.val p.val c.uses.val k → ∃ u, c.uses.val[k]? = some u ∧ u.weak = true := by
        intro k h
        induction h with
        | own h w => exact ⟨_,h,w⟩
        | @passed a b _ edge ih =>
          exfalso
          obtain ⟨u,u_,weak_⟩ := ih
          obtain ⟨n,r,q,less,r_,auto,parent,a_,_⟩ := edge
          have size : p.val.length = d0.val.length := by have := congrArg List.length places; simpa [requests] using this
          have n_ : n < d0.val.length := size ▸ less
          have request : (requests d0.val u0.val)[n]? = some (rowOf d0.val[n] r) := by
            simp [requests,List.getElem?_mapIdx,n_,r_]
          obtain ⟨pa,pa_,a_⟩ := Option.map_eq_some_iff.mp a_
          have q_ : q.val < d0.val.length := size ▸ (List.getElem?_eq_some_iff.mp pa_).1
          have asked : (requests d0.val u0.val)[q.val]? = some (rowOf d0.val[q.val] ((u0.val[q.val]?).getD plain)) := by
            simp [requests,List.getElem?_mapIdx,q_]
          have at_ : a = (MachoLink.Libraries.names (joined (requests d0.val u0.val))).idxOf d0.val[q.val].install_name := by
            have := congrArg (·[q.val]?) places
            simp only [List.getElem?_map,pa_,asked,Option.map_some,Option.some.injEq] at this
            rw [← a_,this]; rfl
          have inside : d0.val[q.val].install_name ∈ MachoLink.Libraries.names (joined (requests d0.val u0.val)) :=
            MachoLink.Libraries.mem_joined (List.mem_of_getElem? asked)
          have a_less := List.idxOf_lt_length_of_mem inside
          rw [← at_] at a_less
          have named := List.getElem_idxOf (List.idxOf_lt_length_of_mem inside)
          have less' : a < (joined (requests d0.val u0.val)).length := by simpa [MachoLink.Libraries.names] using a_less
          have row : (joined (requests d0.val u0.val))[a]? = some (joined (requests d0.val u0.val))[a] := List.getElem?_eq_getElem less'
          obtain ⟨x,v,_,v_,is⟩ := rows_at.mp (by rw [list]; exact row)
          have v_ : c.uses.val[a]? = some v := v_
          rw [show c.uses.val[a]? = some u from u_] at v_
          obtain rfl := Option.some.inj v_
          have := alone _ (List.mem_of_getElem? request) q.val (by simp [rowOf,useOf,parent]) (by simp [rowOf,useOf,auto]) _ asked _ (List.mem_of_getElem? row) (by
            have : (MachoLink.Libraries.names (joined (requests d0.val u0.val)))[a] = d0.val[q.val].install_name := by simp only [at_]; exact named
            simpa [MachoLink.Libraries.names,rowOf] using this)
          rw [is] at this
          have w : u.weak = false := this
          rw [weak_] at w; cases w
      apply List.ext_getElem?
      intro k
      cases h : u1.val[k]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp h
        have long : c.uses.val.length = u1.val.length := long
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
      | some y =>
        have less := (List.getElem?_eq_some_iff.mp h).1
        have long : c.uses.val.length = u1.val.length := long
        have x_ : c.uses.val[k]? = some c.uses.val[k] := List.getElem?_eq_getElem (by omega)
        obtain ⟨is,more⟩ := alike k _ _ x_ h
        rw [x_,← is]
        have : y.weak = c.uses.val[k].weak := by
          cases w : y.weak with
          | true =>
            obtain ⟨u,u_,uw⟩ := own k (weak k y h w)
            rw [x_] at u_
            rw [Option.some.inj u_,uw]
          | false =>
            cases w' : c.uses.val[k].weak with
            | false => rfl
            | true => rw [more w'] at w; cases w
        rw [this]; rfl
  have m_ : c.dylibs.val.length = (joined (requests d0.val u0.val)).length := by
    rw [← list,rows,List.length_zipWith]; omega
  have count : Slice.len u1 = alloc.vec.Vec.len c.dylibs := UScalar.eq_of_val_eq (by simp [u1_,same])
  obtain ⟨long,lifted_⟩ := MachoDylibUses.weaken_is into reads weakened
  rw [count] at lifted_
  have unused_ := MachoDylibUses.unused_is into reads idle1
  obtain ⟨size,gone⟩ := MachoDylibLeave.leaving_is leave
  have same2 : c.dylibs.val.length = u2.val.length := by rw [long,u1_,same]
  obtain ⟨stay,_⟩ := MachoDylibLeave.remove_is (u := ⟨u2⟩) same2 removed
  simp only [whole] at size gone
  let imps := importsOf ordinals spares (alloc.vec.Vec.len c.dylibs) xs
  have at_ : ∀ (k : Nat) r, (joined (requests d0.val u0.val))[k]? = some r → ∃ x v b, c.dylibs.val[k]? = some x ∧ u2.val[k]? = some v ∧ r = rowOf x b ∧
      rowOf x v = r.settled (spared imps k) := by
    intro k r h
    obtain ⟨x,u,x_,u_,is⟩ := rows_at.mp (by rw [list]; exact h)
    obtain ⟨b,v_,when_⟩ := lifted_ k u (by rw [u1_]; exact u_)
    refine ⟨x,_,u,x_,v_,is,?_⟩
    have b_ : b = (!u.weak && spared imps k) := by
      rw [Bool.eq_iff_iff,when_,Bool.and_eq_true,Bool.not_eq_true',spared_is]
    rw [is,b_]
    rfl
  have all : rows c.dylibs.val u2.val = ((joined (requests d0.val u0.val)).zipIdx).map fun x => x.1.settled (spared imps x.2) := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map,List.getElem?_zipIdx]
    cases h : (joined (requests d0.val u0.val))[k]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      refine List.getElem?_eq_none_iff.mpr ?_
      rw [rows,List.length_zipWith]; omega
    | some r =>
      obtain ⟨x,v,_,x_,v_,_,is⟩ := at_ k r h
      rw [rows_at.mpr ⟨x,v,x_,v_,rfl⟩,is]; simp
  refine ⟨alloc.vec.Vec.len c.dylibs,by simpa using m_,?_,?_⟩
  rotate_left
  · intro j n h
    have wide : (rows c.dylibs.val u2.val).length ≤ Std.Usize.max := by
      rw [rows,List.length_zipWith]; have := c.dylibs.property; omega
    have long2 : (rows c.dylibs.val u2.val).length = g.val.length := by rw [size,rows,List.length_zipWith]; omega
    obtain ⟨r,p,kept,numbers,put⟩ := MachoDylibKeep.aligned (alloc.vec.Vec.from (rows c.dylibs.val u2.val) wide) (alloc.vec.Vec.deref g) (by
      rw [whole]; simpa using long2)
    obtain ⟨r2,kept2,is⟩ := MachoDylibKeep.keep_exact (alloc.vec.Vec.from (rows c.dylibs.val u2.val) wide) (alloc.vec.Vec.deref g)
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
    have here : j < (joined (requests d0.val u0.val)).length := by omega
    obtain ⟨x,v,_,x_,v_,_,settled⟩ := at_ j _ (List.getElem?_eq_getElem here)
    refine ⟨_,(joined (requests d0.val u0.val))[j].settled (spared imps j),List.getElem?_eq_getElem here,?_,rfl⟩
    · rw [stay,← settled]
      rw [is] at this
      simp only [alloc.vec.Vec.from_val] at this
      refine Eq.trans this ?_
      have e := rows_at.mpr ⟨x,v,x_,v_,rfl⟩
      rw [← List.getElem?_eq_getElem]
      exact e
  rw [stay,whole]
  show survivors (rows c.dylibs.val u2.val) g.val = _
  rw [all,survivors_filter (fun x => idle imps x.2 && goes collect x.1) _ _ _ 0 (by rw [size]; exact m_)]
  · rfl
  · intro k r h
    obtain ⟨x,v,b,x_,v_,is,settled⟩ := at_ k r h
    rw [gone k x x_,v_]
    have idle_ : decide (k ∈ idle_.val.map (·.val)) = idle imps k := by
      rw [Bool.eq_iff_iff,decide_eq_true_iff,unused_ k,idle_is]
      exact and_iff_right (by have := (List.getElem?_eq_some_iff.mp x_).1; simpa using this)
    rw [idle_]
    simp only [Option.getD_some,settled,Nat.zero_add]
    rfl

/-- **The libraries of the image are the ones that the command asks for.** `deps` is what the header's proof gives for the list that the writer gets. -/
theorem libraries_right (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse}
    (alone : Alone d0.val u0.val) {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {l : MachoLink.Meaning.Link} {x : MachoLink.Meaning.Seen} {ordinals spares places d3 u3}
    (steps : Steps d0 u0 imports inst ordinals spares l.job.options.collectLibraries places d3 u3)
    (lists : MachoLink.Libraries.Lists (joined (requests d0.val u0.val)) l.job.linked.toList) (deps : x.view.dependencies.toList = (rows d3.val u3.val).map Row.dependency)
    (agrees : ∀ count : Std.Usize, count.val = (joined (requests d0.val u0.val)).length →
      MachoLink.Libraries.Agrees l.job.options.collectLibraries (importsOf ordinals spares count xs) (joined (requests d0.val u0.val)) x) : l.Libraries x := by
  obtain ⟨count,count_,list,_⟩ := list_is merges alone into reads steps
  exact MachoLink.Libraries.right lists (by rw [deps,list]) (agrees count count_)

/-- **Where a library of the command is in the image** (`Assigned.Written.libraries`): at the place that `renumber` gives the row which stands for it. -/
theorem places_right (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse}
    (alone : Alone d0.val u0.val) {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs)
    {l : MachoLink.Meaning.Link} {x : MachoLink.Meaning.Seen} {ordinals spares places d3 u3}
    (steps : Steps d0 u0 imports inst ordinals spares l.job.options.collectLibraries places d3 u3)
    (deps : x.view.dependencies.toList = (rows d3.val u3.val).map Row.dependency) {library : Nat → Option Nat}
    (stand : ∀ k n, library k = some n → ∃ (j : Nat) (r : Row) (y : MachoLink.Linked) (p : Std.Usize), l.job.linked[k]? = some y ∧
      (joined (requests d0.val u0.val))[j]? = some r ∧ r.Is y ∧ places.val[j]? = some (some p) ∧ p.val = n) :
    ∀ k n, library k = some n → ∃ (y : MachoLink.Linked) (d : MachoLink.Dependency), l.job.linked[k]? = some y ∧ x.view.dependencies[n]? = some d ∧
      d.installName = y.library.installName := by
  intro k n h
  obtain ⟨j,r,y,p,y_,r_,is,put,rfl⟩ := stand k n h
  obtain ⟨_,_,_,leads⟩ := list_is merges alone into reads steps
  obtain ⟨r2,z,r2_,z_,same⟩ := leads j p put
  obtain rfl := Option.some.inj (r_.symm.trans r2_)
  refine ⟨y,z.dependency,y_,?_,?_⟩
  · rw [← Array.getElem?_toList,deps,List.getElem?_map,z_]; rfl
  · rw [is.name,← same]; rfl

#print axioms list_is
#print axioms libraries_right
#print axioms places_right

end MachoLibraryStage

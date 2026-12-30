import Straight
import LoopInverse
import MachoDylibKeep
import MachoDylibPlan
import MachoLinkLibraries

/-! Bald's list of libraries: requests for one library are joined at the place of the first, as `joined` does. -/
open Aeneas Aeneas.Std Result
open MachoLink.Libraries (Use Row link joined names)
open bald_macho_dylib_plan
namespace MachoDylibCombine
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

export LoopInverse (step got rounds indexed)

/-! ## Bald's records -/

def useOf (u : bald_macho_core.DylibUse) : Use where
  weak := u.weak
  spared := u.optional
  reexport := u.reexport
  upward := u.upward
  needed := u.needed
  implicit := u.autolinked
  parent := u.reexport_parent.map (·.val)

def rowOf (d : bald_macho_dylib.MachoDylib) (u : bald_macho_core.DylibUse) : Row where
  «name» := d.install_name
  current := d.current_version.val
  compatibility := d.compatibility_version.val
  strippable := d.dead_strippable
  use := useOf u

/-- The list as Bald holds it: libraries, and beside them how they are used. -/
def rows (d : List bald_macho_dylib.MachoDylib) (u : List bald_macho_core.DylibUse) : List Row := List.zipWith rowOf d u

def plain : bald_macho_core.DylibUse := ⟨false,false,false,false,false,false,none⟩

/-- The requests. One without options has the usual ones. -/
def requests (d : List bald_macho_dylib.MachoDylib) (u : List bald_macho_core.DylibUse) : List Row :=
  d.mapIdx fun i x => rowOf x ((u[i]?).getD plain)

/-- `bald_macho_dylib_merge` joins the names of two libraries, and nothing else. -/
def Merges : Prop := ∀ a b r, bald_macho_dylib_merge.merge a b = ok r →
  r.install_name = a.install_name ∧ r.current_version = a.current_version ∧ r.compatibility_version = a.compatibility_version ∧ r.dead_strippable = a.dead_strippable

theorem join_is (a b : bald_macho_core.DylibUse) : ∃ r, join a b = ok r ∧ useOf r = (useOf a).join (useOf b) := ⟨_,rfl,rfl⟩

/-! ## Places in a list -/

theorem at_ {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at run
  unfold alloc.vec.Vec.index_usize at run
  change (match v.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = _ at run
  cases h : v.val[i.val]? with
  | none => rw [h] at run; simp at run
  | some y => rw [h] at run; rw [got run]

theorem at_mut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at run
  unfold alloc.vec.Vec.index_mut_usize at run
  obtain ⟨y,one,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : y = x ∧ alloc.vec.Vec.set v i = back := by simpa using run
  exact ⟨at_ (by rw [alloc.vec.Vec.index_slice_index]; exact one),fun y => by simp⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← got run]; simp
  · simp at run

/-! ## The table of names -/

/-- The table has the place of each name in the list. -/
def Maps (seen : std.collections.hash.map.HashMap String Std.Usize) (l : List String) : Prop :=
  seen.entries.map (fun e => (e.1,e.2.val)) = l.zipIdx.reverse

theorem looked {seen : std.collections.hash.map.HashMap String Std.Usize} {l : List String} (m : Maps seen l) (q : String) :
    (std.collections.hash.map.place alloc.string.String.Insts.CoreCmpEq q seen.entries = ok none ∧ q ∉ l) ∨
    ∃ p v, std.collections.hash.map.place alloc.string.String.Insts.CoreCmpEq q seen.entries = ok (some p) ∧ seen.entries[p]? = some (q,v) ∧
      l[v.val]? = some q := by
  rw [std.collections.hash.map.place.spec _ _ _ (fun x => rfl)]
  cases h : seen.entries.findIdx? (fun e => decide (q = e.1)) with
  | none =>
    refine .inl ⟨rfl,fun inside => ?_⟩
    obtain ⟨n,less,is⟩ := List.getElem_of_mem inside
    have : (q,n) ∈ seen.entries.map (fun e => (e.1,e.2.val)) := by
      rw [m,List.mem_reverse,List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem less,is]
    obtain ⟨e,he,eq⟩ := List.mem_map.mp this
    have no := List.findIdx?_eq_none_iff.mp h e he
    have : e.1 = q := congrArg Prod.fst eq
    simp [this] at no
  | some p =>
    obtain ⟨inside,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have is : q = seen.entries[p].1 := by simpa using is
    refine .inr ⟨p,seen.entries[p].2,rfl,by rw [List.getElem?_eq_getElem inside]; congr 1; rw [is],?_⟩
    have : (q,seen.entries[p].2.val) ∈ l.zipIdx.reverse := by
      rw [← m]
      exact List.mem_map.mpr ⟨seen.entries[p],List.getElem_mem inside,by rw [is]⟩
    rw [List.mem_reverse,List.mem_zipIdx_iff_getElem?] at this
    exact this

theorem link_new {l : List Row} {x : Row} (h : x.name ∉ names l) : link l x = l ++ [x] := by
  unfold link
  have : l.findIdx? (·.name == x.name) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro y hy
    have : y.name ≠ x.name := fun e => h (e ▸ List.mem_map_of_mem hy)
    simpa using this
  rw [this]

theorem link_old {l : List Row} {x : Row} {i : Nat} (distinct : (names l).Nodup) (h : (names l)[i]? = some x.name) :
    link l x = l.modify i fun y => { y with use := y.use.join x.use } := by
  unfold link
  have : l.findIdx? (·.name == x.name) = some i := by
    rw [MachoLink.Libraries.findIdx_names,List.findIdx?_eq_some_iff_getElem]
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨inside,by simp [is],fun j hj => ?_⟩
    have : (names l)[j] ≠ x.name := by
      rw [← is]
      exact fun e => absurd ((List.Nodup.getElem_inj_iff distinct).mp e) (by omega)
    simpa using this
  rw [this]

/-! ## The loop -/

/-- The list after `n` requests. The requests to come are still at their places. -/
structure Upto (d0 : List bald_macho_dylib.MachoDylib) (u0 : List bald_macho_core.DylibUse) (n : Nat) (d : alloc.vec.Vec bald_macho_dylib.MachoDylib)
    (u : alloc.vec.Vec bald_macho_core.DylibUse) (seen : std.collections.hash.map.HashMap String Std.Usize) (places : Option (alloc.vec.Vec Std.Usize)) : Prop where
  few : u.val.length ≤ n ∧ n ≤ d0.length
  size : d.val.length = d0.length
  same : rows (d.val.take u.val.length) u.val = joined ((requests d0 u0).take n)
  rest : d.val.drop n = d0.drop n
  table : Maps seen (names (joined ((requests d0 u0).take n)))
  places : ∀ c ∈ places, c.val.map (·.val) = ((requests d0 u0).take n).map fun r => (names (joined ((requests d0 u0).take n))).idxOf r.name

theorem request_at {d0 : List bald_macho_dylib.MachoDylib} {u0 : List bald_macho_core.DylibUse} {n : Nat} {x} (h : d0[n]? = some x) :
    (requests d0 u0).take (n+1) = (requests d0 u0).take n ++ [rowOf x ((u0[n]?).getD plain)] := by
  have : (requests d0 u0)[n]? = some (rowOf x ((u0[n]?).getD plain)) := by simp [requests,List.getElem?_mapIdx,h]
  rw [List.take_add_one,this]; rfl

theorem joined_snoc (l : List Row) (x : Row) : joined (l ++ [x]) = link (joined l) x := by simp [joined]

theorem rows_names (d : List bald_macho_dylib.MachoDylib) (u : List bald_macho_core.DylibUse) (same : d.length = u.length) :
    names (rows d u) = d.map (·.install_name) := by
  induction d generalizing u with
  | nil => simp [rows,names]
  | cons x d ih =>
    match u, same with
    | y :: u, same => simpa [rows,names,rowOf] using ih u (by simpa using same)

theorem rows_set {d : List bald_macho_dylib.MachoDylib} {u : List bald_macho_core.DylibUse} {i : Nat} {x y} (h : d[i]? = some x) (g : u[i]? = some y) {x' y'}
    (f : Row → Row) (is : rowOf x' y' = f (rowOf x y)) : rows (d.set i x') (u.set i y') = (rows d u).modify i f := by
  apply List.ext_getElem?
  intro k
  simp only [rows,List.getElem?_zipWith,List.getElem?_modify,List.getElem?_set]
  by_cases e : i = k
  · subst e
    have a := (List.getElem?_eq_some_iff.mp h).1
    have b := (List.getElem?_eq_some_iff.mp g).1
    have h : d[i] = x := (List.getElem?_eq_some_iff.mp h).2
    have g : u[i] = y := (List.getElem?_eq_some_iff.mp g).2
    simp [a,b,h,g,is]
  · simp [e]

theorem get_is {u0 : Slice bald_macho_core.DylibUse} {i : Std.Usize} {o o1 r}
    (a : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_core.DylibUse) u0 i = ok o)
    (b : core.option.Option.copied bald_macho_core.DylibUse.Insts.CoreMarkerCopy o = ok o1)
    (c : core.option.Option.unwrap_or_default bald_macho_core.DylibUse.Insts.CoreDefaultDefault o1 = ok r) : r = (u0.val[i.val]?).getD plain := by
  have a : o = u0.val[i.val]? := by simpa [core.slice.Slice.get,core.slice.index.Usize.get] using a.symm
  have b : o1 = o := by simpa using b.symm
  subst a b
  cases h : u0.val[i.val]? with
  | none => rw [h] at c; simpa [core.option.Option.unwrap_or_default,bald_macho_core.DylibUse.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,plain] using c.symm
  | some x => rw [h] at c; simpa [core.option.Option.unwrap_or_default] using c.symm

theorem round {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} (merges : Merges) {d u seen ranks places} {index : Std.Usize} {y}
    (k : Upto d0.val u0.val index.val d u seen places) (run : combine_loop1.body u0 d u seen ranks places index = ok (.cont y)) :
    y.2.2.2.2.2.val = index.val+1 ∧ Upto d0.val u0.val y.2.2.2.2.2.val y.1 y.2.1 y.2.2.1 y.2.2.2.2.1 ∧ y.2.2.2.2.1.isSome = places.isSome := by
  obtain ⟨d',u',seen',ranks',places',index'⟩ := y
  dsimp only
  unfold combine_loop1.body at run
  dsimp only at run
  split at run
  rotate_left
  · simp at run
  rename_i less
  have less : index.val < d.val.length := by simpa using less
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,o_,run⟩ := step run
  obtain ⟨o1,o1_,run⟩ := step run
  obtain ⟨input,input_,run⟩ := step run
  have input_ := get_is o_ o1_ input_
  obtain ⟨rank,_,run⟩ := step run
  obtain ⟨md,md_,run⟩ := step run
  have md_ := at_ md_
  obtain ⟨s,s_,run⟩ := step run
  obtain rfl : md.install_name = s := by simpa [alloc.string.String.Insts.CoreCloneClone.clone] using s_
  obtain ⟨⟨e,back⟩,entry,run⟩ := step run
  have old : d0.val[index.val]? = some md := by
    have := congrArg (·[0]?) k.rest
    simpa [md_] using this.symm
  have taken := request_at (u0 := u0.val) old
  rw [← input_] at taken
  set before := (requests d0.val u0.val).take index.val with before_
  have joins : joined ((requests d0.val u0.val).take (index.val+1)) = link (joined before) (rowOf md input) := by rw [taken,joined_snoc]
  have distinct := MachoLink.Libraries.joined_distinct before
  have width : (d.val.take u.val.length).length = u.val.length := by rw [List.length_take]; have := k.few; omega
  have named : names (joined before) = (d.val.take u.val.length).map (·.install_name) := by rw [← k.same,rows_names _ _ width]
  have many : (names (joined before)).length = u.val.length := by rw [named,List.length_map,width]
  unfold std.collections.hash.map.HashMap.entry at entry
  have size := k.size
  have few := k.few
  obtain ⟨⟨d2,u2,s2,r2,into⟩,arm,run⟩ := step run
  have done_ : (u2.val.length ≤ index.val+1 ∧ index.val+1 ≤ d0.val.length) ∧ d2.val.length = d0.val.length ∧
      rows (d2.val.take u2.val.length) u2.val = link (joined before) (rowOf md input) ∧ d2.val.drop (index.val+1) = d0.val.drop (index.val+1) ∧
      Maps s2 (names (link (joined before) (rowOf md input))) ∧ into.val = (names (link (joined before) (rowOf md input))).idxOf md.install_name := by
    have rest : d.val.drop (index.val+1) = d0.val.drop (index.val+1) := by
      have := congrArg (List.drop 1) k.rest
      simpa [List.drop_drop] using this
    clear run
    rcases looked k.table md.install_name with ⟨none_,fresh⟩ | ⟨p,v,some_,there,is⟩
    · rw [none_] at entry
      simp only [bind_ok] at entry
      obtain ⟨rfl,rfl⟩ : std.collections.hash.map.Entry.Vacant ⟨seen.entries,md.install_name⟩ = e ∧ _ = back := by simpa using entry
      obtain ⟨⟨i2,back2⟩,ins,arm⟩ := step arm
      obtain ⟨rfl,rfl⟩ : alloc.vec.Vec.len u = i2 ∧ _ = back2 := by simpa [std.collections.hash.map.VacantEntry.insert] using ins
      obtain ⟨u3,u3_,arm⟩ := step arm
      have u3_ := pushed u3_
      obtain ⟨r3,_,arm⟩ := step arm
      simp only [lift,bind_ok] at arm
      obtain ⟨d3,d3_,arm⟩ := step arm
      obtain ⟨d4,is4,long,front,back_⟩ := MachoDylibKeep.swapped d.slice (alloc.vec.Vec.len u) index (by simpa using few.1) (by exact less)
      rw [is4] at d3_
      obtain rfl := got d3_
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : alloc.vec.Vec.mk d4 = d2 ∧ u3 = u2 ∧ _ = s2 ∧ r3 = r2 ∧ alloc.vec.Vec.len u = into := by
        simpa [alloc.vec.Vec.deref_mut] using arm
      have front : d4.val.take (u.val.length+1) = d.val.take u.val.length ++ [md] := by
        have e : d.val[index.val] = md := (List.getElem?_eq_some_iff.mp md_).2
        have m_ : (alloc.vec.Vec.len u).val = u.val.length := by simp
        rw [m_] at front
        rw [← e]; exact front
      have fresh' : (rowOf md input).name ∉ names (joined before) := fresh
      rw [link_new fresh']
      refine ⟨by simp [u3_]; omega,long.trans size,?_,back_.trans rest,?_,?_⟩
      · rw [u3_,List.length_append]
        change rows (d4.val.take (u.val.length+1)) _ = _
        rw [front,rows,List.zipWith_append width,← rows,k.same]; rfl
      · have := k.table
        unfold Maps at this ⊢
        simp only [std.collections.hash.map.Entry.entries,List.map_cons,this,names,List.map_append,List.map_nil,List.zipIdx_append,List.reverse_append]
        rw [show (requests d0.val u0.val).take index.val = before from rfl]
        simp [rowOf,← many,names]
      · rw [names,List.map_append,← names,List.idxOf_append,ite_eq_right fresh]
        simp [rowOf,many]
    · rw [some_] at entry
      simp only [bind_ok] at entry
      obtain ⟨rfl,rfl⟩ : std.collections.hash.map.Entry.Occupied ⟨seen.entries,p⟩ = e ∧ _ = back := by simpa using entry
      obtain ⟨w,w_,arm⟩ := step arm
      obtain rfl : v = w := by simpa [std.collections.hash.map.OccupiedEntry.get,there] using w_
      obtain ⟨⟨du,back1⟩,du_,arm⟩ := step arm
      obtain ⟨du_,back1_⟩ := at_mut du_
      obtain ⟨du1,du1_,arm⟩ := step arm
      have joint : useOf du1 = (useOf du).join (useOf input) := by rw [← got du1_]; rfl
      obtain ⟨⟨u3,r3⟩,u3_,arm⟩ := step arm
      have u3_ : u3 = back1 du1 := by
        revert u3_
        cases ranks with
        | none => intro h; exact (congrArg Prod.fst (got h)).symm
        | some r =>
          intro h
          obtain ⟨_,_,h⟩ := step h
          obtain ⟨_,_,h⟩ := step h
          obtain ⟨_,_,h⟩ := step h
          exact (congrArg Prod.fst (got h)).symm
      obtain ⟨⟨md1,back2⟩,m1,arm⟩ := step arm
      obtain ⟨m1,back2_⟩ := at_mut m1
      obtain ⟨⟨dup,md2⟩,_,arm⟩ := step arm
      obtain ⟨⟨md3,back3⟩,m3,arm⟩ := step arm
      obtain ⟨m3,back3_⟩ := at_mut m3
      obtain ⟨md4,md4_,arm⟩ := step arm
      have kept := merges _ _ _ md4_
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : back3 md4 = d2 ∧ u3 = u2 ∧ _ = s2 ∧ r3 = r2 ∧ v = into := by simpa using arm
      have inside : v.val < u.val.length := (List.getElem?_eq_some_iff.mp du_).1
      have d_ : (back3 md4).val = (d.val.set index.val md2).set v.val md4 := by rw [back3_,back2_]
      have u_ : u3.val = u.val.set v.val du1 := by rw [u3_,back1_]
      have m3 : (d.val.take u.val.length)[v.val]? = some md3 := by
        rw [back2_,List.getElem?_set_ne (by omega)] at m3
        rw [List.getElem?_take_of_lt inside,m3]
      have member : (rowOf md input).name ∈ names (joined before) := List.mem_of_getElem? is
      rw [MachoLink.Libraries.names_link,ite_eq_left member,link_old distinct is]
      refine ⟨by rw [u_,List.length_set]; omega,by rw [d_,List.length_set,List.length_set,size],?_,?_,k.table,?_⟩
      · rw [d_,u_,List.length_set,List.take_set,List.take_set,List.set_eq_of_length_le (i := index.val) (by rw [width]; exact few.1),
          rows_set m3 du_ (fun y => { y with use := y.use.join (rowOf md input).use }) ?_,k.same]
        simp only [rowOf,kept,joint]
      · rw [d_,List.drop_set_of_lt (by omega),List.drop_set_of_lt (by omega),rest]
      · obtain ⟨here,name_⟩ := List.getElem?_eq_some_iff.mp is
        rw [← name_,List.Nodup.idxOf_getElem distinct]
  obtain ⟨c,c_,run⟩ := step run
  obtain ⟨next,add,run⟩ := step run
  obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; omega)
  have j_ : j.val = index.val+1 := j_
  obtain rfl : j = next := by
    simp only [add',wadd,lift] at add
    exact got add
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : d2 = d' ∧ u2 = u' ∧ s2 = seen' ∧ r2 = ranks' ∧ c = places' ∧ j = index' := by simpa using run
  obtain ⟨some1,some2,some3,some4,some5,some6⟩ := done_
  rw [j_]
  refine ⟨rfl,⟨some1,some2,by rw [joins]; exact some3,some4,by rw [joins]; exact some5,?_⟩,?_⟩
  · intro c' hc'
    cases places with
    | none => obtain rfl := got c_; cases hc'
    | some old_ =>
      obtain ⟨w,w_,c_⟩ := step c_
      obtain rfl := got c_
      obtain rfl : w = c' := by simpa using hc'
      rw [pushed w_,joins,taken,List.map_append,List.map_append,k.places old_ rfl]
      congr 1
      · apply List.map_congr_left
        intro r hr
        refine (MachoLink.Libraries.idx_link ?_).symm
        exact MachoLink.Libraries.mem_joined hr
      · simp only [List.map_cons,List.map_nil,some6]; rfl
  · cases places with
    | none => obtain rfl := got c_; rfl
    | some old_ => obtain ⟨w,w_,c_⟩ := step c_; obtain rfl := got c_; rfl

theorem loop_is {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} (merges : Merges) {u seen ranks places}
    (empty : u.val = [] ∧ seen.entries = [] ∧ ∀ c ∈ places, c.val = []) {d' u' ranks' places'}
    (run : combine_loop1 d0 u0 u seen ranks places 0#usize = ok (d',u',ranks',places')) :
    u'.val.length ≤ d'.val.length ∧ rows (d'.val.take u'.val.length) u'.val = joined (requests d0.val u0.val) ∧ places'.isSome = places.isSome ∧
      ∀ c ∈ places', c.val.map (·.val) = (requests d0.val u0.val).map fun r => (names (joined (requests d0.val u0.val))).idxOf r.name := by
  unfold combine_loop1 at run
  refine rounds (left := fun x => d0.val.length - x.2.2.2.2.2.val)
    (keeps := fun x => Upto d0.val u0.val x.2.2.2.2.2.val x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 ∧ x.2.2.2.2.1.isSome = places.isSome)
    (post := fun r => r.2.1.val.length ≤ r.1.val.length ∧ rows (r.1.val.take r.2.1.val.length) r.2.1.val = joined (requests d0.val u0.val) ∧
      r.2.2.2.isSome = places.isSome ∧ ∀ c ∈ r.2.2.2, c.val.map (·.val) = (requests d0.val u0.val).map fun r => (names (joined (requests d0.val u0.val))).idxOf r.name)
    ?_ ?_ _ (d',u',ranks',places') ⟨⟨?_,rfl,?_,rfl,?_,?_⟩,rfl⟩ run
  · rintro ⟨d,u,seen,ranks,places,index⟩ y ⟨k,same⟩ body
    obtain ⟨n,k',same'⟩ := round merges k body
    dsimp only at *
    have := k'.few.2
    exact ⟨⟨k',same'.trans same⟩,by omega⟩
  · rintro ⟨d,u,seen,ranks,places,index⟩ r ⟨k,same⟩ body
    dsimp only at *
    unfold combine_loop1.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      obtain ⟨⟨_,_,_,_,_⟩,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · rename_i more
      have more : ¬ index.val < d.val.length := by simpa using more
      obtain rfl : (d,u,ranks,places) = r := by simpa using body
      have size := k.size
      have few := k.few
      have all : (requests d0.val u0.val).take index.val = requests d0.val u0.val := List.take_of_length_le (by simp [requests]; omega)
      have same_ := k.same
      have places_ := k.places
      rw [all] at same_ places_
      exact ⟨(show u.val.length ≤ d.val.length by omega),same_,same,places_⟩
  · simp [empty.1]
  · simp [empty.1,rows,joined]
  · simp [Maps,empty.2.1,joined,names]
  · intro c hc; simp [empty.2.2 c hc]

theorem options_are {u0 : Slice bald_macho_core.DylibUse} {i w} (run : combine_loop0 ⟨u0,0⟩ false false = ok (i,w)) :
    i = u0.val.any (·.reexport_parent.isSome) ∧ w = u0.val.any (·.weak) := by
  unfold combine_loop0 at run
  refine rounds (left := fun x => u0.val.length - x.1.i)
    (keeps := fun x => x.1.slice = u0 ∧ x.2.1 = (u0.val.take x.1.i).any (·.reexport_parent.isSome) ∧ x.2.2 = (u0.val.take x.1.i).any (·.weak))
    (post := fun r => r.1 = u0.val.any (·.reexport_parent.isSome) ∧ r.2 = u0.val.any (·.weak)) ?_ ?_ _ (i,w) ⟨rfl,by simp,by simp⟩ run
  · rintro ⟨⟨s,n⟩,i,w⟩ y ⟨rfl,i_,w_⟩ body
    dsimp only at *
    unfold combine_loop0.body at body
    cases h : s.val.drop n with
    | nil => rw [LoopRounds.noItem s n h] at body; simp at body
    | cons x l =>
      rw [(LoopRounds.item s n x l h).1] at body
      simp only [bind_ok,uncurry] at body
      have inside : n < s.val.length := by by_contra no; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
      have x_ : s.val[n]? = some x := by have := congrArg (·[0]?) h; simpa using this
      obtain rfl : _ = y := by simpa using body
      refine ⟨⟨rfl,?_,?_⟩,by dsimp only; omega⟩
      · dsimp only; rw [List.take_add_one,x_,i_]; simp
      · dsimp only; rw [List.take_add_one,x_,w_]; simp
  · rintro ⟨⟨s,n⟩,i,w⟩ r ⟨rfl,i_,w_⟩ body
    dsimp only at *
    unfold combine_loop0.body at body
    cases h : s.val.drop n with
    | cons x l => rw [(LoopRounds.item s n x l h).1] at body; simp at body
    | nil =>
      rw [LoopRounds.noItem s n h] at body
      obtain rfl : (i,w) = r := by simpa using body
      rw [List.take_of_length_le (List.drop_eq_nil_iff.mp h)] at i_ w_
      exact ⟨i_,w_⟩

/-- **One load command for each install name.** The list is that of the requests, joined. `canonical` says where each request went. -/
theorem combine_is (merges : Merges) {d0 : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u0 : Slice bald_macho_core.DylibUse} {previous : Bool} {r}
    (run : combine d0 u0 previous = ok r) :
    r.dylibs.val.length = r.uses.val.length ∧ rows r.dylibs.val r.uses.val = joined (requests d0.val u0.val) ∧
      r.canonical.isSome = (previous || u0.val.any (·.reexport_parent.isSome) && u0.val.any (·.weak)) ∧
      ∀ c ∈ r.canonical, c.val.map (·.val) = (requests d0.val u0.val).map fun x => (names (joined (requests d0.val u0.val))).idxOf x.name := by
  unfold combine at run
  have run := (Straight.pass (x := (⟨u0,0⟩ : core.slice.iter.Iter bald_macho_core.DylibUse)) rfl _).symm.trans run
  obtain ⟨⟨i,w⟩,options,run⟩ := step run
  obtain ⟨rfl,rfl⟩ := options_are options
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,bind_ok] at run
  obtain ⟨ranks,_,run⟩ := step run
  obtain ⟨b,b_,run⟩ := step run
  obtain ⟨c0,c0_,run⟩ := step run
  obtain ⟨⟨d1,u1,r1,c1⟩,looped,run⟩ := step run
  obtain ⟨d2,cut,run⟩ := step run
  obtain rfl := got run
  have b_ : b = (previous || u0.val.any (·.reexport_parent.isSome) && u0.val.any (·.weak)) := by
    revert b_
    cases previous <;> cases u0.val.any (·.reexport_parent.isSome) <;> cases u0.val.any (·.weak) <;> simp
  have c0_ : c0.isSome = b ∧ ∀ c ∈ c0, c.val = [] := by
    revert c0_
    cases b with
    | false => intro h; obtain rfl := got h; simp
    | true =>
      intro h
      obtain ⟨c,c_,h⟩ := step h
      obtain rfl := got h
      obtain rfl := got c_
      exact ⟨rfl,by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨le_,same,some_,places⟩ := loop_is merges ⟨by simp [alloc.vec.Vec.with_capacity],rfl,c0_.2⟩ looped
  obtain ⟨d',cut',d_⟩ := Straight.result (alloc.vec.Vec.truncate_spec d1 (alloc.vec.Vec.len u1))
  rw [cut'] at cut
  obtain rfl := got cut
  have d_ : d'.val = d1.val.take u1.val.length := by rw [d_]; simp
  have long : d'.val.length = u1.val.length := by rw [d_,List.length_take]; exact Nat.min_eq_left le_
  exact ⟨long,by rw [d_]; exact same,by rw [some_,c0_.1,b_],places⟩

#print axioms combine_is

end MachoDylibCombine

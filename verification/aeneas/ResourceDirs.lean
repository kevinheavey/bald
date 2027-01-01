import ResourceSteps

/-! The directories of a resource tree. When they are written, every entry of a type or name leads to a directory with the right counts,
and the lists `texts` and `leaves` have each field that still waits. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps
namespace ResourceDirs
set_option linter.unusedSimpArgs false

theorem step {α β} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | cont x' => loop body x' = ok y | done z => z = y := by
  rw [loop.eq_def] at h
  obtain ⟨c,run,h⟩ := got h
  refine ⟨c,run,?_⟩
  cases c with
  | cont x' => exact h
  | done z => simpa using h

theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; rw [← h]; simp
  · simp at h

theorem indexed {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    simp at h
    subst h
    simpa using e

theorem vec_indexed {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  exact indexed (s := v.slice) h

/-- The place of the field, and what it is for. A name counts from one, since zero is for the type. -/
def text (t : tree.Text) : Nat × Nat × Nat := (t.at.val,t.typ.val,t.name.val)
def data (d : tree.Data) : Nat × Nat × Nat × Nat := (d.at.val,d.typ.val,d.name.val,d.leaf.val)

def textTag (t : tree.Text) : Tag := if t.name.val = 0 then .typ t.typ.val else .name t.typ.val (t.name.val-1)
def leafTag (d : tree.Data) : Tag := .leaf d.typ.val d.name.val d.leaf.val

/-- The first word of an entry at `at_`: the number, or a string for which `texts` has the place. -/
def Titled (s : State) (texts : List tree.Text) (at_ i j : Nat) : names.Name → Prop
  | .Id id => Holds s at_ 4 id.val
  | .String _ => (at_,i,j) ∈ texts.map text

/-- The entry of name `j` of type `i` leads to its directory, whose entries wait. -/
def NameAt (s : State) (texts : List tree.Text) (leaves : List tree.Data) (i j : Nat) (n : tree.Named) (at_ : Nat) : Prop :=
  ∃ e, e < 2^31 ∧ Holds s (at_+4) 4 (e+2^31) ∧ Titled s texts at_ i (j+1) n.name ∧ Holds s (e+12) 2 0 ∧ Holds s (e+14) 2 n.leaves.val.length ∧
    ∀ k < n.leaves.val.length, (e+16+8*k,i,j,k) ∈ leaves.map data

theorem Titled.grow {T : Tag → Prop} {s s' : State} {xs ys : List tree.Text} {a i j : Nat} {n : names.Name} (h : Titled s xs a i j n) (g : Grows T s s')
    (sub : ∀ x ∈ xs, x ∈ ys) : Titled s' ys a i j n := by
  cases n with
  | Id id => exact Holds.grow h g
  | String cs =>
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨x,sub x m,e⟩

theorem NameAt.grow {T : Tag → Prop} {s s' : State} {xs ys : List tree.Text} {ds es : List tree.Data} {i j a : Nat} {n : tree.Named} (h : NameAt s xs ds i j n a)
    (g : Grows T s s') (sub : ∀ x ∈ xs, x ∈ ys) (sub' : ∀ d ∈ ds, d ∈ es) : NameAt s' ys es i j n a := by
  obtain ⟨e,small,h1,h2,h3,h4,h5⟩ := h
  refine ⟨e,small,h1.grow g,h2.grow g sub,h3.grow g,h4.grow g,fun k lt => ?_⟩
  obtain ⟨d,m,e⟩ := List.mem_map.mp (h5 k lt)
  exact List.mem_map.mpr ⟨d,sub' d m,e⟩

def isText (n : names.Name) : Bool := match n with | .String _ => true | .Id _ => false

/-- The strings among the names. Their entries have to come first. -/
def strings (xs : List α) (f : α → names.Name) : Nat := xs.countP fun x => isText (f x)

/-- The counts of a directory at `d`. -/
def Counted (s : State) (d : Nat) (xs : List α) (f : α → names.Name) : Prop :=
  Holds s (d+12) 2 (strings xs f) ∧ Holds s (d+14) 2 (xs.length-strings xs f)

/-! ## Languages -/

private theorem languages_loop (languages : Slice tree.Leaf) (at_ typ row : Std.Usize) (room : at_.val+16+8*languages.val.length ≤ Std.Usize.max) (n : Nat) :
    ∀ (k : Std.Usize) (leaves leaves' : alloc.vec.Vec tree.Data), languages.val.length-k.val = n → k.val ≤ languages.val.length →
      tree.language_level_loop ⟨k,Slice.len languages⟩ leaves languages at_ typ row = ok leaves' →
      ∃ ds, leaves'.val = leaves.val ++ ds ∧ ds.map data = (List.range' k.val n).map fun k => (at_.val+16+8*k,typ.val,row.val,k) := by
  have len : (Slice.len languages).val = languages.val.length := by simp
  induction n with
  | zero =>
    intro k leaves leaves' left le h
    unfold tree.language_level_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.language_level_loop.body,next_none k (Slice.len languages) (by omega),bind_ok,uncurry,bind_tc_ok] at run
    simp at run
    subst run
    simp at h
    exact ⟨[],by simp [h],rfl⟩
  | succ n ih =>
    intro k leaves leaves' left le h
    unfold tree.language_level_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨k',kv,nx⟩ := next_some k (Slice.len languages) (by omega)
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize at_ 16#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize k 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    simp only [tree.language_level_loop.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',lift] at run
    obtain ⟨l,_,run⟩ := got run
    obtain ⟨ls,push,run⟩ := got run
    simp at run
    subst run
    obtain ⟨ds,are,map_⟩ := ih k' ls leaves' (by omega) (by omega) h
    refine ⟨{ «at» := p, order := l.order, typ := typ, «name» := row, leaf := k } :: ds,by rw [are,pushed push]; simp,?_⟩
    rw [List.map_cons,map_,List.range'_succ,List.map_cons,kv]
    congr 1
    simp only [data,Prod.mk.injEq,and_true]
    omega

theorem languages_run {leaves leaves' : alloc.vec.Vec tree.Data} {languages : Slice tree.Leaf} {typ row at_ : Std.Usize}
    (room : at_.val+16+8*languages.val.length ≤ Std.Usize.max) (h : tree.language_level leaves languages (typ,row) at_ = ok leaves') :
    ∃ ds, leaves'.val = leaves.val ++ ds ∧ ds.map data = (List.range languages.val.length).map fun k => (at_.val+16+8*k,typ.val,row.val,k) := by
  rw [List.range_eq_range']
  exact languages_loop languages at_ typ row room _ 0#usize leaves leaves' rfl (Nat.zero_le _) h

/-! ## Names -/

/-- What waits after the names of a type from number `j` on. -/
structure Pending (s : State) (i j : Nat) (xs : List tree.Text) (ds : List tree.Data) : Prop where
  texts : ∀ x ∈ xs, x.typ.val = i ∧ j < x.name.val ∧ Waits s x.at.val 4 (textTag x)
  once : xs.Pairwise fun x y => textTag x ≠ textTag y
  leaves : ∀ d ∈ ds, d.typ.val = i ∧ j ≤ d.name.val ∧ Waits s d.at.val 8 (leafTag d)
  each : ds.Pairwise fun d e => leafTag d ≠ leafTag e

/-- A string waits for its place. -/
def noting (n : names.Name) (t : tree.Text) : List tree.Text := match n with | .String _ => [t] | .Id _ => []

theorem noted {texts texts' : alloc.vec.Vec tree.Text} {n : names.Name} {t : tree.Text} (h : tree.note texts n t = ok texts') :
    texts'.val = texts.val ++ noting n t := by
  unfold noting
  unfold tree.note tree.is_text at h
  cases n with
  | String cs => simp at h; exact pushed h
  | Id id => simp at h; simp [h]

set_option maxHeartbeats 1000000 in
private theorem names_loop (names1 : Slice tree.Named) (at_ typ : Std.Usize) (n : Nat) :
    ∀ (j : Std.Usize) (s : State) (out out' : alloc.vec.Vec Std.U8) (texts texts' : alloc.vec.Vec tree.Text) (leaves leaves' : alloc.vec.Vec tree.Data),
      names1.val.length-j.val = n → j.val ≤ names1.val.length → s.out = out.val →
      (∀ k, j.val ≤ k → k < names1.val.length → Waits s (at_.val+16+8*k) 8 (.name typ.val k)) →
      tree.name_level_loop ⟨j,Slice.len names1⟩ out texts leaves at_ typ names1 = ok (.Ok (),out',texts',leaves') →
      ∃ s' xs ds, s'.out = out'.val ∧ texts'.val = texts.val ++ xs ∧ leaves'.val = leaves.val ++ ds ∧ Grows (fun t => ∃ k ≥ j.val, t = .name typ.val k) s s' ∧
        Pending s' typ.val j.val xs ds ∧
        ∀ k n, j.val ≤ k → names1.val[k]? = some n → NameAt s' xs ds typ.val k n (at_.val+16+8*k) := by
  have len : (Slice.len names1).val = names1.val.length := by simp
  induction n with
  | zero =>
    intro j s out out' texts texts' leaves leaves' left le is waits h
    unfold tree.name_level_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.name_level_loop.body,next_none j (Slice.len names1) (by omega),bind_ok,uncurry,bind_tc_ok] at run
    simp at run
    subst run
    simp at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨s,[],[],is,by simp,by simp,.refl _ _,⟨by simp,.nil,by simp,.nil⟩,fun k n lo hk => by
      have := (List.getElem?_eq_some_iff.mp hk).1; omega⟩
  | succ n ih =>
    intro j s out out' texts texts' leaves leaves' left le is waits h
    unfold tree.name_level_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j',jv,nx⟩ := next_some j (Slice.len names1) (by omega)
    have mine := waits j.val (Nat.le_refl _) (by omega)
    have top : out.val.length ≤ Std.Usize.max := out.property
    have inside := mine.room
    rw [is] at inside
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize at_ 16#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize j 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    obtain ⟨j1,add1,wadd1,j1v⟩ := Straight.plusSize j 1#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at j1v
    simp only [tree.name_level_loop.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',add1,wadd1,lift] at run
    obtain ⟨nm,hn,run⟩ := got run
    have hn := indexed hn
    obtain ⟨⟨o1,out1⟩,dir,run⟩ := got run
    cases o1 with
    | none =>
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | some child =>
    obtain ⟨s1,is1,g1,cv,_,h12,h14,w1⟩ := directory_step (fun k => .leaf typ.val j.val k) is (by simp) dir
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_ok,bind_ok,uncurry_apply_pair,alloc.vec.Vec.deref_mut] at run
    obtain ⟨⟨o2,sl⟩,ent,run⟩ := got run
    cases o2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u =>
    have mine1 := mine.grow g1 (by simp)
    rw [show at_.val+16+8*j.val = p.val by omega] at mine1
    obtain ⟨s2,is2,g2,small,lead,named⟩ := entry_step (is1.trans rfl) mine1 ent
    simp only [bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨texts1,note,run⟩ := got run
    obtain ⟨leaves1,lang,run⟩ := got run
    simp at run
    subst run
    have note := noted note
    have top1 : out1.val.length ≤ Std.Usize.max := out1.property
    have deep : child.val+16+8*nm.leaves.val.length ≤ s1.out.length := by
      by_cases z : nm.leaves.val.length = 0
      · have := h14.room; omega
      · have := (w1 (nm.leaves.val.length-1) (by simp; omega)).room; omega
    have viewed : (alloc.vec.Vec.deref nm.leaves).val = nm.leaves.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨ds0,are0,map0⟩ := languages_run (by rw [viewed]; rw [is1] at deep; omega) lang
    rw [viewed] at map0
    obtain ⟨s',xs,ds,is',tx,lv,g3,pend,all⟩ := ih j' s2 { slice := sl } out' texts1 texts' leaves1 leaves' (by omega) (by omega) is2
      (fun k lo hi => ((waits k (by omega) hi).grow g1 (by simp)).grow g2 (by simp; omega)) h
    have later : ∀ t, (∃ k ≥ j'.val, t = Tag.name typ.val k) → ∃ k ≥ j.val, t = Tag.name typ.val k := fun t ⟨k,ge,e⟩ => ⟨k,by omega,e⟩
    let xs0 := noting nm.name { «at» := p, order := nm.order, typ := typ, «name» := j1 }
    have mem0 : ∀ x ∈ xs0, x.at = p ∧ x.typ = typ ∧ x.name = j1 ∧ Waits s2 p.val 4 (.name typ.val j.val) := by
      intro x m
      simp only [xs0,noting] at m
      cases e : nm.name with
      | Id id => rw [e] at m; simp at m
      | String cs =>
        rw [e] at m named
        obtain rfl := List.mem_singleton.mp m
        exact ⟨rfl,rfl,rfl,named⟩
    have tag0 : ∀ x ∈ xs0, textTag x = .name typ.val j.val := by
      intro x m
      obtain ⟨_,e1,e2,_⟩ := mem0 x m
      unfold textTag
      rw [e1,e2,ite_eq_right (by omega),show j1.val-1 = j.val by omega]
    have dat0 : ∀ d ∈ ds0, ∃ k < nm.leaves.val.length, data d = (child.val+16+8*k,typ.val,j.val,k) := by
      intro d m
      have := List.mem_map_of_mem (f := data) m
      rw [map0] at this
      obtain ⟨k,lt,e⟩ := List.mem_map.mp this
      exact ⟨k,List.mem_range.mp lt,e.symm⟩
    refine ⟨s',xs0 ++ xs,ds0 ++ ds,is',by rw [tx,note,List.append_assoc],by rw [lv,are0,List.append_assoc],
      (g1.trans (g2.trans g3 (V := fun t => ∃ k ≥ j.val, t = Tag.name typ.val k) (fun t e => ⟨j.val,Nat.le_refl _,e⟩) later) (by simp) (fun _ h => h)),⟨?_,?_,?_,?_⟩,?_⟩
    · intro x m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨e0,e1,e2,w⟩ := mem0 x m
        exact ⟨by rw [e1],by rw [e2]; omega,by rw [tag0 x m,e0]; exact w.grow g3 (by simp; omega)⟩
      · obtain ⟨a,b,c⟩ := pend.texts x m
        exact ⟨a,by omega,c⟩
    · refine List.pairwise_append.mpr ⟨?_,pend.once,fun x m y m' => ?_⟩
      · simp only [xs0,noting]; split <;> simp
      · obtain ⟨a,b,_⟩ := pend.texts y m'
        rw [tag0 x m]
        unfold textTag
        rw [ite_eq_right (by omega)]
        simp; omega
    · intro d m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨k,lt,e⟩ := dat0 d m
        simp only [data,Prod.mk.injEq] at e
        obtain ⟨e1,e2,e3,e4⟩ := e
        refine ⟨e2,by omega,?_⟩
        rw [leafTag,e1,e2,e3,e4]
        exact ((w1 k (by simpa using lt)).grow g2 (by simp)).grow g3 (by simp)
      · obtain ⟨a,b,c⟩ := pend.leaves d m
        exact ⟨a,by omega,c⟩
    · refine List.pairwise_append.mpr ⟨?_,pend.each,fun d m e m' => ?_⟩
      · have : (ds0.map data).Pairwise fun a b => a.2.2.2 ≠ b.2.2.2 := by
          rw [map0,List.pairwise_map]
          exact List.nodup_range.imp fun h => h
        refine (List.pairwise_map.mp this).imp fun h e => h ?_
        simp only [leafTag,Tag.leaf.injEq] at e
        exact e.2.2
      · obtain ⟨k,_,e1⟩ := dat0 d m
        obtain ⟨_,b,_⟩ := pend.leaves e m'
        simp only [data,Prod.mk.injEq] at e1
        simp only [leafTag,ne_eq,Tag.leaf.injEq]
        omega
    · intro k n lo hk
      by_cases first : k = j.val
      · subst first
        cases hn.symm.trans hk
        have here : NameAt s2 (xs0 ++ xs) (ds0 ++ ds) typ.val j.val nm (at_.val+16+8*j.val) := by
          rw [show at_.val+16+8*j.val = p.val by omega]
          refine ⟨child.val,small,lead,?_,by simpa using h12.grow g2,by simpa using h14.grow g2,fun k lt => ?_⟩
          · cases e : nm.name with
            | Id id => rw [e] at named; exact named
            | String cs =>
              refine List.mem_map.mpr ⟨{ «at» := p, order := nm.order, typ := typ, «name» := j1 },List.mem_append_left _ (by simp [xs0,noting,e]),?_⟩
              simp [text,j1v]
          · rw [List.map_append,map0]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩)
        exact here.grow g3 (fun _ h => h) (fun _ h => h)
      · exact (all k n (by omega) hk).grow (.refl (fun _ => False) s') (fun _ m => List.mem_append_right _ m) (fun _ m => List.mem_append_right _ m)

/-- The names of a type. Its own directory is at `at_`. -/
theorem names_run {names1 : Slice tree.Named} {at_ typ : Std.Usize} {s : State} {out out' : alloc.vec.Vec Std.U8} {texts texts' : alloc.vec.Vec tree.Text}
    {leaves leaves' : alloc.vec.Vec tree.Data} (is : s.out = out.val) (waits : ∀ k < names1.val.length, Waits s (at_.val+16+8*k) 8 (.name typ.val k))
    (h : tree.name_level out texts leaves (typ,names1) at_ = ok (.Ok (),out',texts',leaves')) :
    ∃ s' xs ds, s'.out = out'.val ∧ texts'.val = texts.val ++ xs ∧ leaves'.val = leaves.val ++ ds ∧ Grows (fun t => ∃ k, t = .name typ.val k) s s' ∧
      Pending s' typ.val 0 xs ds ∧ ∀ k n, names1.val[k]? = some n → NameAt s' xs ds typ.val k n (at_.val+16+8*k) := by
  obtain ⟨s',xs,ds,a,b,c,g,d,e⟩ := names_loop names1 at_ typ _ 0#usize s out out' texts texts' leaves leaves' rfl (Nat.zero_le _) is (fun k _ => waits k) h
  exact ⟨s',xs,ds,a,b,c,g.mono fun _ ⟨k,_,e⟩ => ⟨k,e⟩,d,fun k n => e k n (Nat.zero_le _)⟩

/-! ## Types -/

/-- The entry of type `i` leads to its directory, which has the names. -/
def TypeAt (s : State) (texts : List tree.Text) (leaves : List tree.Data) (i : Nat) (y : tree.Typed) (at_ : Nat) : Prop :=
  ∃ d, d < 2^31 ∧ Holds s (at_+4) 4 (d+2^31) ∧ Titled s texts at_ i 0 y.name ∧ Counted s d y.names.val (·.name) ∧
    ∀ j n, y.names.val[j]? = some n → NameAt s texts leaves i j n (d+16+8*j)

private theorem is_text_run (n : names.Name) : tree.is_text n = ok (isText n) := by
  unfold isText
  unfold tree.is_text; cases n <;> rfl

private theorem counted_add (c : Std.Usize) (b : Bool) (room : c.val < Std.Usize.max) :
    ∃ d : Std.Usize, c + core.convert.num.FromUsizeBool.from b = ok d ∧ Std.Usize.wrapping_add c (core.convert.num.FromUsizeBool.from b) = d ∧ d.val = c.val+(if b then 1 else 0) := by
  have v : (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by cases b <;> simp [core.convert.num.FromUsizeBool.from]
  obtain ⟨d,a,w,e⟩ := Straight.plusSize c (core.convert.num.FromUsizeBool.from b) (by rw [v]; split <;> omega)
  exact ⟨d,a,w,by rw [e,v]⟩

private theorem count_names (xs : Slice tree.Named) (n : Nat) : ∀ (i : Nat) (c r : Std.Usize), xs.val.length-i = n → c.val ≤ i → i ≤ xs.val.length →
    tree.type_directory_loop ⟨xs,i⟩ c = ok r → r.val = c.val+strings (xs.val.drop i) (·.name) := by
  have top : xs.val.length ≤ Std.Usize.max := xs.property
  induction n with
  | zero =>
    intro i c r left small le h
    unfold tree.type_directory_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.type_directory_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < xs.val.length by omega] at run
    subst run
    simp at h
    rw [List.drop_eq_nil_of_le (by omega),h]; rfl
  | succ n ih =>
    intro i c r left small le h
    have lt : i < xs.val.length := by omega
    unfold tree.type_directory_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨xs,i⟩ = ok (some xs.val[i],⟨xs,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.type_directory_loop.body,next,bind_ok,uncurry,bind_tc_ok,is_text_run,lift] at run
    obtain ⟨d,add,wadd,dv⟩ := counted_add c (isText xs.val[i].name) (by omega)
    simp only [add,wadd,bind_ok] at run
    simp at run
    subst run
    rw [ih (i+1) d r (by omega) (by rw [dv]; split <;> omega) (by omega) h,dv,List.drop_eq_getElem_cons lt]
    unfold strings
    rw [List.countP_cons]
    dsimp only
    omega

theorem count_types (xs : Slice tree.Typed) (n : Nat) : ∀ (i : Nat) (c r : Std.Usize), xs.val.length-i = n → c.val ≤ i → i ≤ xs.val.length →
    tree.directories_loop0 ⟨xs,i⟩ c = ok r → r.val = c.val+strings (xs.val.drop i) (·.name) := by
  have top : xs.val.length ≤ Std.Usize.max := xs.property
  induction n with
  | zero =>
    intro i c r left small le h
    unfold tree.directories_loop0 at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.directories_loop0.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < xs.val.length by omega] at run
    subst run
    simp at h
    rw [List.drop_eq_nil_of_le (by omega),h]; rfl
  | succ n ih =>
    intro i c r left small le h
    have lt : i < xs.val.length := by omega
    unfold tree.directories_loop0 at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨xs,i⟩ = ok (some xs.val[i],⟨xs,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.directories_loop0.body,next,bind_ok,uncurry,bind_tc_ok,is_text_run,lift] at run
    obtain ⟨d,add,wadd,dv⟩ := counted_add c (isText xs.val[i].name) (by omega)
    simp only [add,wadd,bind_ok] at run
    simp at run
    subst run
    rw [ih (i+1) d r (by omega) (by rw [dv]; split <;> omega) (by omega) h,dv,List.drop_eq_getElem_cons lt]
    unfold strings
    rw [List.countP_cons]
    dsimp only
    omega

private theorem strings_le (xs : List α) (f : α → names.Name) : strings xs f ≤ xs.length := List.countP_le_length

/-- The directory of type `i` is there, and its entries wait. -/
theorem type_directory_step {s : State} {out out' : alloc.vec.Vec Std.U8} {names1 : Slice tree.Named} {k : Std.Usize} (i : Nat) (is : s.out = out.val)
    (h : tree.type_directory out names1 = ok (some k,out')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun _ => False) s s' ∧ Counted s' k.val names1.val (·.name) ∧ ∀ j < names1.val.length, Waits s' (k.val+16+8*j) 8 (.name i j) := by
  unfold tree.type_directory at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok] at h
  obtain ⟨c,run,h⟩ := got h
  have cv := count_names names1 _ 0 0#usize c rfl (Nat.le_refl _) (Nat.zero_le _) run
  have cv : c.val = strings names1.val (·.name) := by simpa using cv
  have len : (Slice.len names1).val = names1.val.length := by simp
  obtain ⟨s',is',g,_,_,a,b,w⟩ := directory_step (fun j => .name i j) is (by rw [cv,len]; exact strings_le _ _) h
  exact ⟨s',is',g,⟨by rw [← cv]; exact a,by rw [← cv,← len]; exact b⟩,fun j lt => w j (by rw [len]; exact lt)⟩

#print axioms names_run
end ResourceDirs

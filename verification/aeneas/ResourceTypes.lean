import ResourceDirs

/-! All directories of a resource tree, in both orders: GNU ld has the names of a type right after it, and LLD all types first. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs
namespace ResourceTypes
set_option linter.unusedSimpArgs false

/-- The lists have fields that wait, each once. -/
structure Open (s : State) (xs : List tree.Text) (ds : List tree.Data) : Prop where
  texts : ∀ x ∈ xs, Waits s x.at.val 4 (textTag x)
  once : xs.Pairwise fun x y => textTag x ≠ textTag y
  leaves : ∀ d ∈ ds, Waits s d.at.val 8 (leafTag d)
  each : ds.Pairwise fun d e => leafTag d ≠ leafTag e

theorem Open.nil (s : State) : Open s [] [] := ⟨by simp,.nil,by simp,.nil⟩

theorem Open.grow {T : Tag → Prop} {s s' : State} {xs : List tree.Text} {ds : List tree.Data} (h : Open s xs ds) (g : Grows T s s')
    (a : ∀ x ∈ xs, ¬ T (textTag x)) (b : ∀ d ∈ ds, ¬ T (leafTag d)) : Open s' xs ds :=
  ⟨fun x m => (h.texts x m).grow g (a x m),h.once,fun d m => (h.leaves d m).grow g (b d m),h.each⟩

theorem Open.append {s : State} {xs ys : List tree.Text} {ds es : List tree.Data} (h : Open s xs ds) (g : Open s ys es)
    (a : ∀ x ∈ xs, ∀ y ∈ ys, textTag x ≠ textTag y) (b : ∀ d ∈ ds, ∀ e ∈ es, leafTag d ≠ leafTag e) : Open s (xs ++ ys) (ds ++ es) :=
  ⟨fun x m => (List.mem_append.mp m).elim (h.texts x) (g.texts x),List.pairwise_append.mpr ⟨h.once,g.once,a⟩,
    fun d m => (List.mem_append.mp m).elim (h.leaves d) (g.leaves d),List.pairwise_append.mpr ⟨h.each,g.each,b⟩⟩

private theorem tag_typ {x y : tree.Text} (h : textTag x = textTag y) : x.typ.val = y.typ.val ∧ (x.name.val = 0 ↔ y.name.val = 0) := by
  unfold textTag at h
  split at h <;> split at h <;> simp at h <;> simp_all

private theorem tag_is {x : tree.Text} {i : Nat} (h : x.typ.val = i) : textTag x = .typ i ∨ ∃ j, textTag x = .name i j := by
  unfold textTag; rw [h]; split
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

private theorem noting_mem {n : names.Name} {x t : tree.Text} (m : x ∈ noting n t) : x = t ∧ isText n = true := by
  unfold noting at m
  cases n with
  | String cs => exact ⟨List.mem_singleton.mp m,rfl⟩
  | Id id => simp at m

/-- The entry of a type and its own directory. -/
structure Head (s : State) (xs : List tree.Text) (i : Nat) (y : tree.Typed) (d at_ : Nat) : Prop where
  small : d < 2^31
  lead : Holds s (at_+4) 4 (d+2^31)
  titled : Titled s xs at_ i 0 y.name
  counted : Counted s d y.names.val (·.name)

theorem Head.grow {T : Tag → Prop} {s s' : State} {xs ys : List tree.Text} {i d a : Nat} {y : tree.Typed} (h : Head s xs i y d a) (g : Grows T s s')
    (sub : ∀ x ∈ xs, x ∈ ys) : Head s' ys i y d a :=
  ⟨h.small,h.lead.grow g,h.titled.grow g sub,h.counted.1.grow g,h.counted.2.grow g⟩

private theorem head_step {s : State} {out out1 : alloc.vec.Vec Std.U8} {sl : Slice Std.U8} {y : tree.Typed} {i p child : Std.Usize} {texts texts1 : alloc.vec.Vec tree.Text}
    (is : s.out = out.val) (mine : Waits s p.val 8 (.typ i.val)) (dir : tree.type_directory out (alloc.vec.Vec.deref y.names) = ok (some child,out1))
    (ent : tree.entry out1.slice p y.name child = ok (.Ok (),sl)) (note : tree.note texts y.name { «at» := p, order := y.order, typ := i, «name» := 0#usize } = ok texts1) :
    ∃ s2 xs, s2.out = sl.val ∧ Grows (· = .typ i.val) s s2 ∧ texts1.val = texts.val ++ xs ∧ (∀ x ∈ xs, x.typ.val = i.val ∧ x.name.val = 0) ∧ Open s2 xs [] ∧
      Head s2 xs i.val y child.val p.val ∧ ∀ j < y.names.val.length, Waits s2 (child.val+16+8*j) 8 (.name i.val j) := by
  have viewed : (alloc.vec.Vec.deref y.names).val = y.names.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨s1,is1,g1,count,w1⟩ := type_directory_step i.val is dir
  rw [viewed] at count w1
  obtain ⟨s2,is2,g2,small,lead,named⟩ := entry_step (is1.trans rfl) (mine.grow g1 (by simp)) ent
  have all : ∀ x ∈ noting y.name { «at» := p, order := y.order, typ := i, «name» := 0#usize }, x = { «at» := p, order := y.order, typ := i, «name» := 0#usize } := fun x m => (noting_mem m).1
  refine ⟨s2,_,is2,g1.trans g2 (by simp) (fun _ h => h),noted note,fun x m => by rw [all x m]; exact ⟨rfl,rfl⟩,⟨fun x m => ?_,?_,by simp,.nil⟩,⟨small,lead,?_,count.1.grow g2,count.2.grow g2⟩,
    fun j lt => (w1 j lt).grow g2 (by simp)⟩
  · have := all x m
    subst this
    have t := (noting_mem m).2
    cases e : y.name with
    | Id id => rw [e] at t; simp [isText] at t
    | String cs => rw [e] at named; exact named
  · unfold noting; split <;> simp
  · cases e : y.name with
    | Id id => rw [e] at named; exact named
    | String cs => exact List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩

set_option maxHeartbeats 1000000 in
private theorem gnu_loop (types : Slice tree.Typed) (root : Std.Usize) (n : Nat) :
    ∀ (i : Std.Usize) (s : State) (out out' : alloc.vec.Vec Std.U8) (texts texts' : alloc.vec.Vec tree.Text) (leaves leaves' : alloc.vec.Vec tree.Data) (places : alloc.vec.Vec Std.Usize),
      types.val.length-i.val = n → i.val ≤ types.val.length → s.out = out.val →
      (∀ k, i.val ≤ k → k < types.val.length → Waits s (root.val+16+8*k) 8 (.typ k)) →
      tree.directories_loop1 ⟨i,Slice.len types⟩ out texts leaves types true root places = ok (.Ok (),out',texts',leaves') →
      ∃ s' xs ds, s'.out = out'.val ∧ texts'.val = texts.val ++ xs ∧ leaves'.val = leaves.val ++ ds ∧ Grows (fun t => ∃ k ≥ i.val, t = .typ k ∨ ∃ j, t = .name k j) s s' ∧
        Open s' xs ds ∧ (∀ x ∈ xs, i.val ≤ x.typ.val) ∧ (∀ d ∈ ds, i.val ≤ d.typ.val) ∧
        ∀ k y, i.val ≤ k → types.val[k]? = some y → TypeAt s' xs ds k y (root.val+16+8*k) := by
  have len : (Slice.len types).val = types.val.length := by simp
  induction n with
  | zero =>
    intro i s out out' texts texts' leaves leaves' places left le is waits h
    unfold tree.directories_loop1 at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.directories_loop1.body,next_none i (Slice.len types) (by omega),bind_ok,uncurry,bind_tc_ok,ite_true] at run
    simp at run
    subst run
    simp at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨s,[],[],is,by simp,by simp,.refl _ _,.nil _,by simp,by simp,fun k y lo hk => by
      have := (List.getElem?_eq_some_iff.mp hk).1; omega⟩
  | succ n ih =>
    intro i s out out' texts texts' leaves leaves' places left le is waits h
    unfold tree.directories_loop1 at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨i',iv,nx⟩ := next_some i (Slice.len types) (by omega)
    have mine := waits i.val (Nat.le_refl _) (by omega)
    have top : out.val.length ≤ Std.Usize.max := out.property
    have inside := mine.room
    rw [is] at inside
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize root 16#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize i 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    simp only [tree.directories_loop1.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',lift] at run
    obtain ⟨y,hy,run⟩ := got run
    have hy := indexed hy
    obtain ⟨⟨o1,out1⟩,dir,run⟩ := got run
    cases o1 with
    | none =>
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | some child =>
    simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry_apply_pair,alloc.vec.Vec.deref_mut] at run
    obtain ⟨⟨o2,sl⟩,ent,run⟩ := got run
    cases o2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u =>
    simp only [bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨texts1,note,run⟩ := got run
    obtain ⟨places1,_,run⟩ := got run
    simp only [ite_true] at run
    obtain ⟨⟨o3,out3,texts2,leaves1⟩,names_,run⟩ := got run
    cases o3 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u' =>
    simp only [bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at run
    simp at run
    subst run
    rw [show root.val+16+8*i.val = p.val by omega] at mine
    obtain ⟨s2,xs0,is2,g2,tx0,own0,open0,head,w2⟩ := head_step is mine dir ent note
    have viewed : (alloc.vec.Vec.deref y.names).val = y.names.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨s3,xs1,ds1,is3,tx1,lv1,g3,pend,all1⟩ := names_run (s := s2) (out := { slice := sl }) is2 (by rw [viewed]; exact w2) names_
    rw [viewed] at all1
    obtain ⟨s',xs,ds,is',tx,lv,g4,open4,lo4,lo4',all4⟩ := ih i' s3 out3 out' texts2 texts' leaves1 leaves' places1 (by omega) (by omega) is3
      (fun k lo hi => ((waits k (by omega) hi).grow g2 (by simp; omega)).grow g3 (by simp)) h
    have one : Open s3 xs1 ds1 := ⟨fun x m => (pend.texts x m).2.2,pend.once,fun d m => (pend.leaves d m).2.2,pend.each⟩
    have both : Open s3 (xs0 ++ xs1) ds1 := (open0.grow g3 (fun x m => by
        have := own0 x m; unfold textTag; rw [ite_eq_left this.2]; simp) (by simp)).append one
      (fun x m x' m' e => by have := own0 x m; have := (pend.texts x' m').2.1; have := (tag_typ e).2; omega) (by simp)
    have own1 : ∀ x ∈ xs0 ++ xs1, x.typ.val = i.val := fun x m => (List.mem_append.mp m).elim (fun m => (own0 x m).1) (fun m => (pend.texts x m).1)
    have away : ∀ x ∈ xs0 ++ xs1, ¬ ∃ k ≥ i'.val, textTag x = .typ k ∨ ∃ j, textTag x = .name k j := by
      rintro x m ⟨k,ge,e⟩
      rcases tag_is (own1 x m) with t | ⟨j',t⟩ <;> rcases e with e | ⟨j,e⟩ <;> rw [t] at e <;> simp at e <;> omega
    refine ⟨s',(xs0 ++ xs1) ++ xs,ds1 ++ ds,is',by rw [tx,tx1,tx0]; simp,by rw [lv,lv1]; simp,?_,?_,?_,?_,?_⟩
    · refine (g2.trans g3 (V := fun t => ∃ k ≥ i.val, t = .typ k ∨ ∃ j, t = .name k j) ?_ ?_).trans g4 (fun _ h => h) ?_
      · rintro t rfl; exact ⟨_,Nat.le_refl _,.inl rfl⟩
      · rintro t ⟨j,rfl⟩; exact ⟨_,Nat.le_refl _,.inr ⟨j,rfl⟩⟩
      · rintro t ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
    · refine (both.grow g4 away (fun d _ => by simp [leafTag])).append open4 (fun x m x' m' e => ?_) (fun d m d' m' e => ?_)
      · have := own1 x m; have := lo4 x' m'; have := (tag_typ e).1; omega
      · have := (pend.leaves d m).1; have := lo4' d' m'; simp [leafTag] at e; omega
    · intro x m
      rcases List.mem_append.mp m with m | m
      · have := own1 x m; omega
      · have := lo4 x m; omega
    · intro d m
      rcases List.mem_append.mp m with m | m
      · have := (pend.leaves d m).1; omega
      · have := lo4' d m; omega
    · intro k z lo hk
      by_cases first : k = i.val
      · subst first
        cases hy.symm.trans hk
        rw [show root.val+16+8*i.val = p.val by omega]
        have head := (head.grow g3 (ys := (xs0 ++ xs1) ++ xs) (by simp; intro x m; exact .inl m)).grow g4 (fun _ h => h)
        exact ⟨child.val,head.small,head.lead,head.titled,head.counted,fun j n hj => (all1 j n hj).grow g4 (by simp; intro x m; exact .inr (.inl m)) (by simp; intro x m; exact .inl m)⟩
      · obtain ⟨d,small,lead,titled,counted,names_⟩ := all4 k z (by omega) hk
        have g := Grows.refl (fun _ => False) s'
        exact ⟨d,small,lead,titled.grow g (by simp; intro x m; exact .inr (.inr m)),counted,fun j n hj => (names_ j n hj).grow g (by simp; intro x m; exact .inr (.inr m)) (by simp; intro x m; exact .inr m)⟩

/-! ## LLD's order -/

set_option maxHeartbeats 1000000 in
private theorem below_loop (types : Slice tree.Typed) (places : alloc.vec.Vec Std.Usize) (n : Nat) :
    ∀ (i : Std.Usize) (s : State) (out out' : alloc.vec.Vec Std.U8) (texts texts' : alloc.vec.Vec tree.Text) (leaves leaves' : alloc.vec.Vec tree.Data) (r : Option (core.result.Result Unit bald_failure.Failure)),
      types.val.length-i.val = n → i.val ≤ types.val.length → s.out = out.val →
      (∀ (k : Nat) y (d : Std.Usize), i.val ≤ k → types.val[k]? = some y → places.val[k]? = some d → ∀ j < y.names.val.length, Waits s (d.val+16+8*j) 8 (.name k j)) →
      tree.directories_loop1_loop0 ⟨i,Slice.len types⟩ out texts leaves types places = ok (out',texts',leaves',r) → (∃ e, r = some (.Err e)) ∨
      ∃ s' xs ds, s'.out = out'.val ∧ texts'.val = texts.val ++ xs ∧ leaves'.val = leaves.val ++ ds ∧ Grows (fun t => ∃ k ≥ i.val, ∃ j, t = .name k j) s s' ∧
        Open s' xs ds ∧ (∀ x ∈ xs, i.val ≤ x.typ.val ∧ x.name.val ≠ 0) ∧ (∀ d ∈ ds, i.val ≤ d.typ.val) ∧
        ∀ (k : Nat) y (d : Std.Usize), i.val ≤ k → types.val[k]? = some y → places.val[k]? = some d → ∀ (j : Nat) n, y.names.val[j]? = some n → NameAt s' xs ds k j n (d.val+16+8*j) := by
  have len : (Slice.len types).val = types.val.length := by simp
  induction n with
  | zero =>
    intro i s out out' texts texts' leaves leaves' r left le is waits h
    unfold tree.directories_loop1_loop0 at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.directories_loop1_loop0.body,next_none i (Slice.len types) (by omega),bind_ok,uncurry,bind_tc_ok,ite_true] at run
    simp at run
    subst run
    simp at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact .inr ⟨s,[],[],is,by simp,by simp,.refl _ _,.nil _,by simp,by simp,fun k y d lo hk => by
      have := (List.getElem?_eq_some_iff.mp hk).1; omega⟩
  | succ n ih =>
    intro i s out out' texts texts' leaves leaves' r left le is waits h
    unfold tree.directories_loop1_loop0 at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨i',iv,nx⟩ := next_some i (Slice.len types) (by omega)
    simp only [tree.directories_loop1_loop0.body,nx,bind_ok,uncurry,bind_tc_ok,lift] at run
    obtain ⟨y,hy,run⟩ := got run
    have hy := indexed hy
    obtain ⟨d0,hd,run⟩ := got run
    have hd : places.val[i.val]? = some d0 := vec_indexed hd
    obtain ⟨⟨o3,out3,texts2,leaves1⟩,names_,run⟩ := got run
    cases o3 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
      exact .inl ⟨e,h.2.2.2.symm⟩
    | Ok u' =>
    simp only [bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at run
    simp at run
    subst run
    have viewed : (alloc.vec.Vec.deref y.names).val = y.names.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨s3,xs1,ds1,is3,tx1,lv1,g3,pend,all1⟩ := names_run is (by rw [viewed]; exact waits i.val y d0 (Nat.le_refl _) hy hd) names_
    rw [viewed] at all1
    refine (ih i' s3 out3 out' texts2 texts' leaves1 leaves' r (by omega) (by omega) is3
      (fun k y d lo hk hd j lt => (waits k y d (by omega) hk hd j lt).grow g3 (by simp; omega)) h).imp id ?_
    rintro ⟨s',xs,ds,is',tx,lv,g4,open4,lo4,lo4',all4⟩
    have one : Open s3 xs1 ds1 := ⟨fun x m => (pend.texts x m).2.2,pend.once,fun d m => (pend.leaves d m).2.2,pend.each⟩
    have away : ∀ x ∈ xs1, ¬ ∃ k ≥ i'.val, ∃ j, textTag x = .name k j := by
      rintro x m ⟨k,ge,j,e⟩
      rcases tag_is (pend.texts x m).1 with t | ⟨j',t⟩ <;> rw [t] at e <;> simp at e
      omega
    refine ⟨s',xs1 ++ xs,ds1 ++ ds,is',by rw [tx,tx1]; simp,by rw [lv,lv1]; simp,?_,?_,?_,?_,?_⟩
    · refine g3.trans g4 ?_ ?_
      · rintro t ⟨j,rfl⟩; exact ⟨_,Nat.le_refl _,j,rfl⟩
      · rintro t ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
    · refine (one.grow g4 away (fun d _ => by simp [leafTag])).append open4 (fun x m x' m' e => ?_) (fun d m d' m' e => ?_)
      · have := (pend.texts x m).1; have := (lo4 x' m').1; have := (tag_typ e).1; omega
      · have := (pend.leaves d m).1; have := lo4' d' m'; simp [leafTag] at e; omega
    · intro x m
      rcases List.mem_append.mp m with m | m
      · have := pend.texts x m; omega
      · have := lo4 x m; omega
    · intro d m
      rcases List.mem_append.mp m with m | m
      · have := (pend.leaves d m).1; omega
      · have := lo4' d m; omega
    · intro k z d lo hk hp j n hj
      by_cases first : k = i.val
      · subst first
        cases hy.symm.trans hk
        cases hd.symm.trans hp
        exact (all1 j n hj).grow g4 (by simp; intro x m; exact .inl m) (by simp; intro x m; exact .inl m)
      · exact (all4 k z d (by omega) hk hp j n hj).grow (.refl (fun _ => False) s') (by simp; intro x m; exact .inr m) (by simp; intro x m; exact .inr m)

set_option maxHeartbeats 1000000 in
private theorem above_loop (types : Slice tree.Typed) (root : Std.Usize) (out' : alloc.vec.Vec Std.U8) (texts' : alloc.vec.Vec tree.Text) (leaves leaves' : alloc.vec.Vec tree.Data) (n : Nat) :
    ∀ (i : Std.Usize) (s : State) (out : alloc.vec.Vec Std.U8) (texts : alloc.vec.Vec tree.Text) (places : alloc.vec.Vec Std.Usize),
      types.val.length-i.val = n → i.val ≤ types.val.length → s.out = out.val → places.val.length = i.val →
      (∀ k, i.val ≤ k → k < types.val.length → Waits s (root.val+16+8*k) 8 (.typ k)) →
      tree.directories_loop1 ⟨i,Slice.len types⟩ out texts leaves types false root places = ok (.Ok (),out',texts',leaves') →
      ∃ s1 out1 texts1 places1 xs r, s1.out = out1.val ∧ texts1.val = texts.val ++ xs ∧ Grows (fun t => ∃ k ≥ i.val, t = .typ k) s s1 ∧ Open s1 xs [] ∧
        (∀ x ∈ xs, i.val ≤ x.typ.val ∧ x.name.val = 0) ∧ (∀ j < i.val, places1.val[j]? = places.val[j]?) ∧
        (∀ k y, i.val ≤ k → types.val[k]? = some y → ∃ d, places1.val[k]? = some d ∧ Head s1 xs k y d.val (root.val+16+8*k) ∧ ∀ j < y.names.val.length, Waits s1 (d.val+16+8*j) 8 (.name k j)) ∧
        tree.directories_loop1_loop0 ⟨0#usize,Slice.len types⟩ out1 texts1 leaves types places1 = ok (out',texts',leaves',r) ∧ ¬∃ e, r = some (.Err e) := by
  have len : (Slice.len types).val = types.val.length := by simp
  induction n with
  | zero =>
    intro i s out texts places left le is count waits h
    unfold tree.directories_loop1 at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.directories_loop1.body,next_none i (Slice.len types) (by omega),bind_ok,uncurry,bind_tc_ok,Bool.false_eq_true,ite_false] at run
    obtain ⟨⟨o,t,l,r⟩,rest,run⟩ := got run
    refine ⟨s,out,texts,places,[],r,is,by simp,.refl _ _,.nil _,by simp,fun _ _ => rfl,fun k y lo hk => by
      have := (List.getElem?_eq_some_iff.mp hk).1; omega,?_⟩
    cases r with
    | none =>
      simp [uncurry] at run
      subst run
      simp at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨rest,by simp⟩
    | some r =>
      simp [uncurry] at run
      subst run
      simp at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨rest,by simp⟩
  | succ n ih =>
    intro i s out texts places left le is count waits h
    unfold tree.directories_loop1 at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨i',iv,nx⟩ := next_some i (Slice.len types) (by omega)
    have mine := waits i.val (Nat.le_refl _) (by omega)
    have top : out.val.length ≤ Std.Usize.max := out.property
    have inside := mine.room
    rw [is] at inside
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize root 16#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize i 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    simp only [tree.directories_loop1.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',lift] at run
    obtain ⟨y,hy,run⟩ := got run
    have hy := indexed hy
    obtain ⟨⟨o1,out1⟩,dir,run⟩ := got run
    cases o1 with
    | none =>
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | some child =>
    simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry_apply_pair,alloc.vec.Vec.deref_mut] at run
    obtain ⟨⟨o2,sl⟩,ent,run⟩ := got run
    cases o2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u =>
    simp only [bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨texts1,note,run⟩ := got run
    obtain ⟨places1,push,run⟩ := got run
    simp only [Bool.false_eq_true,ite_false] at run
    simp at run
    subst run
    have push := pushed push
    rw [show root.val+16+8*i.val = p.val by omega] at mine
    obtain ⟨s2,xs0,is2,g2,tx0,own0,open0,head,w2⟩ := head_step is mine dir ent note
    obtain ⟨s1,o,t,places2,xs,r,is1,tx,g3,open3,own3,keep,heads,rest⟩ := ih i' s2 { slice := sl } texts1 places1 (by omega) (by omega) is2 (by rw [push]; simp; omega)
      (fun k lo hi => (waits k (by omega) hi).grow g2 (by simp; omega)) h
    have away : ∀ x ∈ xs0, ¬ ∃ k ≥ i'.val, textTag x = .typ k := by
      rintro x m ⟨k,ge,e⟩
      rcases tag_is (own0 x m).1 with t | ⟨j',t⟩ <;> rw [t] at e <;> simp at e
      omega
    refine ⟨s1,o,t,places2,xs0 ++ xs,r,is1,by rw [tx,tx0]; simp,?_,?_,?_,fun j lt => ?_,?_,rest⟩
    · refine g2.trans g3 ?_ ?_
      · rintro t rfl; exact ⟨_,Nat.le_refl _,rfl⟩
      · rintro t ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
    · have := (open0.grow g3 away (by simp)).append open3 (fun x m x' m' e => by
        have := own0 x m; have := own3 x' m'; have := (tag_typ e).1; omega) (by simp)
      simpa using this
    · intro x m
      rcases List.mem_append.mp m with m | m
      · have := own0 x m; omega
      · have := own3 x m; omega
    · rw [keep j (by omega),push,List.getElem?_append_left (by omega)]
    · intro k z lo hk
      by_cases first : k = i.val
      · subst first
        cases hy.symm.trans hk
        rw [show root.val+16+8*i.val = p.val by omega]
        refine ⟨child,?_,head.grow g3 (by simp; intro x m; exact .inl m),fun j lt => (w2 j lt).grow g3 (by simp)⟩
        rw [keep i.val (by omega),push,List.getElem?_append_right (by omega)]
        simp [count]
      · obtain ⟨d,a,b,c⟩ := heads k z (by omega) hk
        exact ⟨d,a,b.grow (.refl (fun _ => False) s1) (by simp; intro x m; exact .inr m),c⟩

/-! ## Both -/

/-- **All directories.** What still waits is in the lists. -/
structure Tree (s : State) (types : List tree.Typed) (xs : List tree.Text) (ds : List tree.Data) : Prop where
  counted : Counted s 0 types (·.name)
  types : ∀ k y, types[k]? = some y → TypeAt s xs ds k y (16+8*k)

private theorem fresh {α} : (alloc.vec.Vec.new α).val = [] := by simp

theorem directories_run {types : Slice tree.Typed} {gnu : Bool} {out' : alloc.vec.Vec Std.U8} {texts' : alloc.vec.Vec tree.Text} {leaves' : alloc.vec.Vec tree.Data}
    (h : tree.directories (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) types gnu = ok (.Ok (),out',texts',leaves')) :
    ∃ s, s.out = out'.val ∧ Tree s types.val texts'.val leaves'.val ∧ Open s texts'.val leaves'.val := by
  let s0 : State := ⟨[],fun _ => none⟩
  unfold tree.directories at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok] at h
  obtain ⟨c,run,h⟩ := got h
  have cv : c.val = strings types.val (·.name) := by simpa using count_types types _ 0 0#usize c rfl (Nat.le_refl _) (Nat.zero_le _) run
  have len : (Slice.len types).val = types.val.length := by simp
  obtain ⟨⟨o1,out1⟩,dir,h⟩ := got h
  cases o1 with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at h
  | some root =>
  obtain ⟨s1,is1,g1,rv,_,a,b,w⟩ := directory_step (s := s0) (fun j => .typ j) (by simp [s0]) (by rw [cv,len]; exact List.countP_le_length) dir
  have rv : root.val = 0 := by simpa [s0] using rv
  simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry_apply_pair] at h
  have count : Counted s1 0 types.val (·.name) := by
    rw [rv,cv] at a; rw [rv,cv,len] at b; exact ⟨a,b⟩
  cases gnu with
  | true =>
    obtain ⟨s',xs,ds,is',tx,lv,g,open_,_,_,all⟩ := gnu_loop types root _ 0#usize s1 out1 out' _ texts' _ leaves' _ rfl (Nat.zero_le _) is1 (fun k _ lt => w k (by rw [len]; exact lt)) h
    rw [fresh,List.nil_append] at tx lv
    subst tx lv
    rw [rv] at all
    exact ⟨s',is',⟨⟨count.1.grow g,count.2.grow g⟩,fun k y hk => by simpa using all k y (Nat.zero_le _) hk⟩,open_⟩
  | false =>
    obtain ⟨s2,out2,texts2,places,xs,r,is2,tx,g,open_,own,_,heads,rest,ne⟩ := above_loop types root out' texts' _ leaves' _ 0#usize s1 out1 _ _ rfl (Nat.zero_le _) is1 (by simp [alloc.vec.Vec.with_capacity])
      (fun k _ lt => w k (by rw [len]; exact lt)) h
    obtain ⟨s',ys,ds,is',tx',lv,g',open',own',_,all⟩ := (below_loop types places _ 0#usize s2 out2 out' texts2 texts' _ leaves' r rfl (Nat.zero_le _) is2 (fun k y d lo hk hd => by
      obtain ⟨d',hd',_,w⟩ := heads k y lo hk
      cases hd.symm.trans hd'
      exact w) rest).resolve_left ne
    rw [fresh,List.nil_append] at tx lv
    subst tx lv
    have away : ∀ x ∈ texts2.val, ¬ ∃ k ≥ (0#usize : Std.Usize).val, ∃ j, textTag x = .name k j := by
      rintro x m ⟨k,_,j,e⟩
      unfold textTag at e
      rw [ite_eq_left (own x m).2] at e
      cases e
    refine ⟨s',is',⟨⟨(count.1.grow g).grow g',(count.2.grow g).grow g'⟩,fun k y hk => ?_⟩,?_⟩
    · obtain ⟨d,hd,head,_⟩ := heads k y (Nat.zero_le _) hk
      rw [rv,show 0+16+8*k = 16+8*k by omega] at head
      have head := head.grow g' (ys := texts'.val) (by rw [tx']; simp; intro x m; exact .inl m)
      exact ⟨d.val,head.small,head.lead,head.titled,head.counted,fun j n hj => (all k y d (Nat.zero_le _) hk hd j n hj).grow (.refl (fun _ => False) s')
        (by rw [tx']; simp; intro x m; exact .inr m) (fun _ m => m)⟩
    · rw [tx']
      simpa using (open_.grow g' away (by simp)).append open' (fun x m y m' e => (own' y m').2 ((tag_typ e).2.mp (own x m).2)) (by simp)

#print axioms directories_run
end ResourceTypes

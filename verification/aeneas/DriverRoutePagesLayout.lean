import DriverRoutePages

/-! Keep the exact number of LOADs through the translated page loop,
optional leading header insertion and the final payload filter. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverRoutePages
open LoadStage bald_layout_builtin_step

variable {ss : List Step.Section} {xs : Slice Step.Section} {order : Slice LoadBody.Id}
  {v : alloc.vec.Vec Seg.Segment} {rules : plain.Rules}

/-- File bytes make the writer use the physical file offset unchanged.
The header-only LOAD is allowed to leave its alignment at zero. -/
def Filed (g : Seg.Segment) : Prop :=
  0 < g.filesz.val ∧ (g.align.val = 0 ∨ valid g.align.val)

structure Keep (ss : List Step.Section) (headers : Std.U64) (g : Seg.Segment) : Prop where
  last : g.last.val < (ss.map grouped).length
  room : g.offset.val + g.filesz.val ≤ Std.U64.max
  keep : LoadCounts.kept (ss.map grouped) headers g = true
  filed : Filed g

theorem payload {ss' : List Step.Section} {T : Step.Section → plain.Traits} {c c' : plain.Cursor}
    {gs : List Step.Segment} (d : ∀ s ∈ ss, Direct s) (l : Groups ss v)
    (laid : LoadLayout.Laid rules T order (v.val.map opened).length (v.val.map opened) gs c c' ss ss')
    (headers : Std.U64) (g') (m : g' ∈ gs) : Keep ss' headers (closed g') := by
  obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
  have lt := (List.getElem?_eq_some_iff.mp f).1
  rw [laid.length] at lt
  have vk : k < v.val.length := by simpa using lt
  let g := v.val[k]
  have at_ : (v.val.map opened)[k]? = some (opened g) := by simp [g,vk]
  obtain ⟨map,_,room⟩ := laid.mapped k _ _ lt at_ f
  obtain ⟨le,high⟩ := inside l g (List.getElem_mem vk)
  let x := ss[g.last.val]
  have atx : ss[g.last.val]? = some x := List.getElem?_eq_getElem high
  have dx := d x (List.getElem_mem high)
  obtain ⟨y,aty,moved,_⟩ := laid.spread.each _ x ⟨k,_,lt,at_,le,Nat.lt_succ_self _⟩ atx
  have dy : Direct y := by
    have pos := lt_of_lt_of_le dx.bytes moved.size.1
    rw [moved.same]
    exact ⟨dx.flags,dx.file,pos,dx.aligned⟩
  have file := (map.stored _ _ le le_rfl aty dy.bits.2.2.1).1
  have addr := (map.memory _ _ le le_rfl aty (by simp [LoadPlace.overlay,dy.bits.2.2.1])).1
  have positive : 0 < g'.filesz.val := by
    have := dy.bytes
    unfold LoadBody.fin at file
    omega
  refine ⟨?_,le_trans room (by scalar_tac),?_,positive,.inr map.align.1⟩
  · rw [List.length_map,laid.spread.length,map.same]; exact high
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [map.same]
    exact (LoadCounts.maps_iff _ _).mpr ⟨_,grouped y,le,le_rfl,by simp [aty],dy.bits.2.2.2⟩

theorem prune {ys : Slice Step.Section} {ss' : List Step.Section} {gs : List Step.Segment}
    {base headers size off finish : Std.U64} {w z : alloc.vec.Vec Seg.Segment} {lead : List Seg.Segment}
    (row : LoadBody.Ordered ys order ss') (ne : 0 < ss'.length)
    (positive : 0 < headers.val) (large : headers.val ≤ size.val)
    (head : Lead rules base size lead) (list : w.val = lead ++ gs.map closed)
    (each : ∀ g ∈ gs, Keep ss' headers (closed g))
    (run : bald_layout_segments.omit_empty_loads w (over grouped ys) order off headers = ok (z,finish)) :
    z.val.length = gs.length + rules.apart.toNat ∧ ∀ g ∈ z.val, Filed g := by
  have front : lead.length = rules.apart.toNat ∧ ∀ g ∈ lead, Keep ss' headers g := by
    unfold Lead at head
    split at head
    · rename_i yes
      obtain ⟨h,e,rfl⟩ := head
      have id := e.symm.trans (header base size)
      simp only [Result.ok.injEq] at id
      subst h
      rw [yes]
      refine ⟨rfl,fun g m => ?_⟩
      obtain rfl := List.mem_singleton.mp m
      refine ⟨by rw [List.length_map]; exact ne,?_,?_,lt_of_lt_of_le positive large,.inl rfl⟩
      · change 0 + size.val ≤ _
        scalar_tac
      · have le : size ≥ headers := (UScalar.le_equiv _ _).mpr large
        simp [LoadCounts.kept,closed,le]
    · rename_i no
      simp [head,Bool.eq_false_iff.mpr no]
  have all_ : ∀ g ∈ w.val, Keep ss' headers g := by
    rw [list]
    intro g m
    rcases List.mem_append.mp m with m|m
    · exact front.2 g m
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact each x mx
  obtain ⟨z',_,run',eq,_⟩ := LoadCounts.pruned w _ _ _ off headers (ordered row)
    (fun g m => (all_ g m).last) (fun g m => (all_ g m).room)
  have id := run.symm.trans run'
  simp only [Result.ok.injEq,Prod.mk.injEq] at id
  obtain rfl := id.1
  rw [List.filter_eq_self.mpr (fun g m => (all_ g m).keep)] at eq
  rw [eq]
  exact ⟨by rw [list,List.length_append,List.length_map,front.1,Nat.add_comm],fun g m => (all_ g m).filed⟩

/-- The page loop starts at the rounded-down base. The skew goes into
the leading file size, whether or not there is a separate header LOAD. -/
theorem pages (row : LoadBody.Ordered xs order ss) (d : ∀ s ∈ ss, Direct s) (ne : ss ≠ [])
    (l : Groups ss v) (small : ss.length < Std.Usize.max) (fit : LoadPlace.Fit rules)
    {base headers : Std.U64} (positive : 0 < headers.val)
    {c : plain.Cursor} (line : c.offset.val + base.val ≤ c.address.val) (init : c.offset = headers)
    {input : alloc.vec.Vec Step.Segment} (list : input.val = v.val.map opened) (now : Bool) :
    ∃ res ys gs b c', plain.layout_with_headers xs order input base c rules now = ok (res,ys,gs,b,c') ∧
      (res = .Ok () → ∀ (w z : alloc.vec.Vec Seg.Segment) finish, w.val = gs.val.map closed →
        bald_layout_segments.omit_empty_loads w (over grouped ys) order c'.offset headers = ok (z,finish) →
        z.val.length = v.val.length + rules.apart.toNat ∧ ∀ g ∈ z.val, Filed g) := by
  obtain ⟨T,tests,_⟩ := RelroTests.tests now
  obtain ⟨skew,within,sv⟩ := SectionStep.within rules.pages.load base fit.load
  have low : skew.val ≤ base.val := by rw [sv]; exact Nat.mod_le _ _
  obtain ⟨b,sub,wrap,bv⟩ := Straight.minus64 base skew low
  have high := c.address.hBounds
  obtain ⟨size,add,more,sz⟩ := Straight.plus64 c.offset skew (by scalar_tac)
  have page : b.val % rules.pages.load.val = 0 := by
    rw [bv,sv]
    exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
  have each : ∀ g ∈ input.slice.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length := by
    change ∀ g ∈ input.val, _
    rw [list]
    intro g m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact inside l x mx
  obtain ⟨res,ys,gs,c',lay,spec⟩ := LoadLayout.laid _ now T tests xs order ss row rules fit (usual d).aligns
    input.slice each (by
      change input.val.Pairwise _
      rw [list]; exact List.pairwise_map.mpr (l.order.imp fun h => h))
    b {c with offset := size} (fun _ => ⟨page,by simp only; omega⟩)
  unfold plain.layout_with_headers
  -- The unchecked build uses wrapping arithmetic at these two sites.
  have arithmetic := And.intro (And.intro sub wrap) (And.intro add more)
  simp only [within,bind_ok,lift,arithmetic,alloc.vec.Vec.deref_mut,uncurry_apply_pair,lay]
  cases res with
  | Err e => exact ⟨.Err e,ys,⟨gs⟩,b,c',by simp only [LoadLayout.broken,bind_ok,LoadLayout.carry],by simp⟩
  | Ok u =>
    obtain ⟨ss',row',_,laid,_⟩ := spec rfl
    have eq : input.slice.val = v.val.map opened := list
    rw [eq] at laid
    have len : gs.val.length = v.val.length := laid.length.trans (List.length_map _)
    have use (lead : List Seg.Segment) (head : Lead rules b size lead) (w z : alloc.vec.Vec Seg.Segment) (finish : Std.U64)
        (e : w.val = lead ++ gs.val.map closed)
        (run : bald_layout_segments.omit_empty_loads w (over grouped ys) order c'.offset headers = ok (z,finish)) :
        z.val.length = gs.val.length + rules.apart.toNat ∧ ∀ g ∈ z.val, Filed g := by
      exact prune row' (by rw [laid.spread.length]; exact List.length_pos_iff.mpr ne) positive
        (by rw [sz,init]; omega) head e (payload d l laid headers) run
    simp only [LoadLayout.fine,bind_ok]
    by_cases own : rules.apart = true
    · have few := HeadStage.count (inside l) l.order
      obtain ⟨out,put,is⟩ := Straight.result (alloc.vec.Vec.insert_spec ⟨gs⟩ 0#usize
        ({ flags := 4#u32, first := 1#usize, last := 0#usize, vaddr := b, paddr := b, offset := 0#u64,
           filesz := size, memsz := size, align := 0#u64 } : Step.Segment) (by simp)
        (by show gs.val.length < _; omega))
      refine ⟨.Ok (),ys,out,b,c',by simp only [own,ite_true,header,bind_ok,put],fun _ w z f e run => ?_⟩
      rw [← len]
      exact use [closed _] (by unfold Lead; rw [ite_eq_left own]; exact ⟨_,header b size,rfl⟩)
        w z f (by rw [e,is]; rfl) run
    · refine ⟨.Ok (),ys,⟨gs⟩,b,c',by simp only [own,Bool.false_eq_true,ite_false],fun _ w z f e run => ?_⟩
      rw [← len]
      exact use [] (by unfold Lead; rw [ite_eq_right own]) w z f e run

#print axioms payload
#print axioms prune
#print axioms pages
end DriverRoutePages

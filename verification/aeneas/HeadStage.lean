import LoadStage
import RelroTests

/-! The default layout with its headers: `layout_with_headers` moves the image base down to a page boundary, uses the shipped
tests of RELRO, and gives the headers a LOAD of their own if no section shares it. Its result is one that `LoadStage`
describes. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place
namespace HeadStage
-- The two builds of the crate do not need the same equations.
set_option linter.unusedSimpArgs false
open LoadStage

/-- LOADs that do not overlap are no more than the sections. -/
theorem count {n : Nat} {l : List Seg.Segment} (each : ∀ g ∈ l, g.first.val ≤ g.last.val ∧ g.last.val < n)
    (order : l.Pairwise fun a b => a.last.val < b.first.val) : l.length ≤ n := by
  have once : (l.map fun g => g.last.val).Nodup := by
    refine List.pairwise_map.mpr (order.imp_of_mem fun {a b} _ mb lt => ?_)
    have := (each b mb).1
    omega
  simpa using (List.Nodup.subperm once (l₂ := List.range n) (fun x mem => by
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (each g mg).2)).length_le

theorem headed (now : Bool) (outsecs : Slice Step.Section) (order : Slice LoadBody.Id) (ss : List Step.Section)
    (o : LoadBody.Ordered outsecs order ss) (u : Usual ss) (r : bald_layout_segments.Grouping) (ins : r.inserted = false)
    (ro : r.rosegment = true) (rules : plain.Rules) (fit : LoadPlace.Fit rules) (small : 4096 ∣ rules.pages.load.val)
    (base headers : Std.U64) (c : plain.Cursor) (line : c.offset.val + base.val ≤ c.address.val)
    (some_ : ss ≠ []) (room : ss.length < Std.Usize.max) (T : Step.Section → plain.Traits)
    (is_T : ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy) :
    ∃ v, bald_layout_segments.default_segments (over grouped outsecs) order r = ok v ∧
      ∀ g : alloc.vec.Vec Step.Segment, g.val = v.val.map opened →
      ∃ (res : core.result.Result Unit plain.Overflow) (outs' : Slice Step.Section) (segs' : alloc.vec.Vec Step.Segment) (base' : Std.U64)
          (c' : plain.Cursor) (size : Std.U64), plain.layout_with_headers outsecs order g base c rules now = ok (res,outs',segs',base',c') ∧
        (base'.val ≤ base.val ∧ base'.val % rules.pages.load.val = 0 ∧ base.val < base'.val + rules.pages.load.val) ∧ size.val + base'.val = c.offset.val + base.val ∧
        (res = .Ok () → c'.address.val < 2^47 → ∀ w : alloc.vec.Vec Seg.Segment, w.val = segs'.val.map closed →
          ∃ v₂ finish ss', bald_layout_segments.omit_empty_loads w (over grouped outs') order c'.offset headers = ok (v₂,finish) ∧
            (headers.val ≤ size.val → Fronted base'.val size.val v₂.val) ∧ LoadBody.Ordered outs' order ss' ∧ LoadBody.Others order outsecs outs' ∧ Starts rules T ss ss' c c' ∧ Protects rules T order ss ss' c c' (v₂.val.map final) ∧ Padded rules order ss ss' ∧ Near rules T order ss ss' v.val.length c.address.val c'.address.val ∧
            ∀ a : BaldStage.Addresses, a.segments = v₂.val.map final → a.finish = finish.val → Paged a rules.pages.load.val →
              Laid (ss.map staged) (ss'.map staged) a size.val ∧ Ends rules T ss ss' a ∧
                (rules.separate = .Loadable → ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) ∧
                ∀ h ∈ a.loads, base'.val ≤ h.segment.vaddr ∧ h.segment.vaddr + h.segment.memsz ≤ c'.address.val) := by
  obtain ⟨T',tests,is'⟩ := RelroTests.tests now
  obtain rfl : T = T' := funext fun s => by
    have a := (is_T s).1.symm.trans (is' s).1
    have b := (is_T s).2.symm.trans (is' s).2
    simp only [Result.ok.injEq] at a b
    cases h : T s; cases h' : T' s; simp_all
  obtain ⟨skew,is,sv⟩ := SectionStep.within rules.pages.load base fit.load
  have low : skew.val ≤ base.val := by rw [sv]; exact Nat.mod_le _ _
  obtain ⟨base',sub₁,sub₂,bv⟩ := Straight.minus64 base skew low
  have high := c.address.hBounds
  obtain ⟨size,add₁,add₂,zv⟩ := Straight.plus64 c.offset skew (by scalar_tac)
  have page : base'.val % rules.pages.load.val = 0 := by
    rw [bv,sv]
    exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
  obtain ⟨v,_,_,_,_,run,-⟩ := LoadStage.layout _ now T tests outsecs order ss o u r ins ro rules fit small base' headers
    { c with offset := size } ⟨page,by simp only; omega⟩ some_
  refine ⟨v,run,fun g is_g => ?_⟩
  obtain ⟨v',res,outs',segs',c',run',lay,spec⟩ := LoadStage.layout _ now T tests outsecs order ss o u r ins ro rules fit small base' headers
    { c with offset := size } ⟨page,by simp only; omega⟩ some_
  obtain rfl : v = v' := by simpa using run.symm.trans run'
  obtain ⟨v',run'',loads⟩ := LoadGroups.grouped r (over grouped outsecs) order (ss.map grouped) (ordered o) ins
  obtain rfl : v = v' := by simpa using run.symm.trans run''
  have inside : ∀ g ∈ v.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length := by
    intro g mem
    obtain ⟨l,lt⟩ := loads.each g mem
    obtain ⟨x,h⟩ := l.starts
    exact ⟨h.2.1,by simpa using lt⟩
  have few := count inside loads.order
  have list : (over opened (alloc.vec.Vec.deref v)).val = v.val.map opened := by simp [over,alloc.vec.Vec.deref]
  have same : g.slice = over opened (alloc.vec.Vec.deref v) := Slice.ext _ _ (Eq.trans is_g list.symm)
  -- Placing LOADs keeps their number.
  have length : res = .Ok () → segs'.val.length = v.val.length := by
    obtain ⟨res₀,o₀,s₀,c₀,again,more⟩ := LoadLayout.laid _ now T tests outsecs order ss o rules fit u.aligns
      (over opened (alloc.vec.Vec.deref v)) (by
        rw [list]; intro g mem
        obtain ⟨g₀,mem₀,rfl⟩ := List.mem_map.mp mem
        exact inside g₀ mem₀) (by
        rw [list]; exact List.pairwise_map.mpr (loads.order.imp fun h => h)) base' { c with offset := size }
      (fun _ => ⟨page,by simp only; omega⟩)
    have e := lay.symm.trans again
    simp only [Result.ok.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    intro fine
    obtain ⟨_,_,_,L,-⟩ := more fine
    rw [L.length,list,List.length_map]
  have down : (base'.val ≤ base.val ∧ base'.val % rules.pages.load.val = 0 ∧ base.val < base'.val + rules.pages.load.val) ∧ size.val + base'.val = c.offset.val + base.val :=
    ⟨⟨by omega,page,by have := Nat.mod_lt base.val (valid_pos fit.load); omega⟩,by omega⟩
  unfold plain.layout_with_headers
  simp only [is,bind_ok,lift,sub₁,sub₂,add₁,add₂,alloc.vec.Vec.deref_mut,uncurry_apply_pair,same,lay]
  cases res with
  | Err e =>
    exact ⟨.Err e,outs',⟨segs'⟩,base',c',size,by simp only [LoadLayout.broken,bind_ok,LoadLayout.carry],down.1,down.2,by simp⟩
  | Ok done =>
    obtain rfl : done = () := rfl
    have number := length rfl
    simp only [LoadLayout.fine,bind_ok]
    by_cases own : rules.apart = true
    · have head := header base' size
      obtain ⟨segs₂,put,is₂⟩ := Straight.result (alloc.vec.Vec.insert_spec ⟨segs'⟩ 0#usize
        ({ flags := 4#u32, first := 1#usize, last := 0#usize, vaddr := base', paddr := base', offset := 0#u64,
           filesz := size, memsz := size, align := 0#u64 } : Step.Segment) (by simp) (by
          show segs'.val.length < _
          omega))
      refine ⟨.Ok (),outs',segs₂,base',c',size,by simp only [own,ite_true,head,bind_ok,put],down.1,down.2,fun _ low w is_w => ?_⟩
      refine spec rfl low w [closed _] (by unfold Lead; rw [ite_eq_left own]; exact ⟨_,head,rfl⟩) ?_
      rw [is_w,is₂]
      rfl
    · refine ⟨.Ok (),outs',⟨segs'⟩,base',c',size,by simp only [own,Bool.false_eq_true,ite_false],down.1,down.2,fun _ low w is_w => ?_⟩
      exact spec rfl low w [] (by unfold Lead; rw [ite_eq_right own]) is_w

#print axioms headed
end HeadStage

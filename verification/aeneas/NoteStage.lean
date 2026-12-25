import NoteGroups
import LoadStage

/-! In the terms of stage 85, a PT_NOTE segment ends inside the loaded part of the file. The notes of a group share a LOAD, so
their addresses and file offsets are equally far apart. -/
open Aeneas Aeneas.Std Result
namespace NoteStage
open bald_layout_note_groups NoteGroups LoadStage
set_option linter.unusedSimpArgs false

def noted (s : Out.Section) : bald_layout_note_groups.bald_layout_merge_types.OutputSection :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

/-- `ss` are the sections of `outsecs` in their final order. -/
def Placed (outsecs : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection)
    (order : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSectionId) (ss : List Out.Section) : Prop :=
  order.val.map (fun id => outsecs.val[number id]?) = ss.map fun s => some (noted s)

variable {outsecs : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection}
  {order : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSectionId}

theorem Placed.at {ss} (p : Placed outsecs order ss) {k : Nat} {x} : At outsecs order k x ↔ ∃ s, ss[k]? = some s ∧ noted s = x := by
  have e := congrArg (·[k]?) p
  simp only [List.getElem?_map] at e
  constructor
  · rintro ⟨id,a,b⟩
    rw [a,Option.map_some,b] at e
    cases h : ss[k]? with
    | none => rw [h] at e; cases e
    | some s => rw [h] at e; exact ⟨s,rfl,(Option.some.inj (Option.some.inj e)).symm⟩
  · rintro ⟨s,a,rfl⟩
    rw [a,Option.map_some] at e
    cases h : order.val[k]? with
    | none => rw [h] at e; cases e
    | some id => rw [h] at e; exact ⟨id,h,Option.some.inj e⟩

theorem Placed.valid {ss} (p : Placed outsecs order ss) : ∀ id ∈ order.val, number id < outsecs.val.length := by
  intro id mem
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  have e := congrArg (·[k]?) p
  simp only [List.getElem?_map,at_,Option.map_some] at e
  cases h : ss[k]? with
  | none => rw [h] at e; cases e
  | some s => rw [h] at e; exact (List.getElem?_eq_some_iff.mp (Option.some.inj e)).1

theorem access_mask {f g : Std.U64} (h : f &&& 5#u64 = g &&& 5#u64) : BaldStage.access f.val = BaldStage.access g.val := by
  have h : f.val &&& 5 = g.val &&& 5 := congrArg UScalar.val h
  have one (n : Nat) : n &&& 1 = (n &&& 5) &&& 1 := (Nat.and_assoc n 5 1).symm
  have four (n : Nat) : n &&& 4 = (n &&& 5) &&& 4 := (Nat.and_assoc n 5 4).symm
  unfold BaldStage.access
  rw [one f.val,four f.val,h,← one,← four]

/-- `note_segment` spans its notes. -/
theorem spans {first last : Std.Usize} {align : Std.U64} {x y} (hx : At outsecs order first.val x) (hy : At outsecs order last.val y)
    (ahead : x.addr.val ≤ y.addr.val) (small : y.addr.val + y.size.val < 2^64) :
    ∃ s, note_segment outsecs order (first,last,align) = ok s ∧ s.offset = x.offset ∧ s.address = x.addr ∧
      s.size.val = y.addr.val + y.size.val - x.addr.val ∧ s.align = core.cmp.impls.OrdU64.max align 1#u64 := by
  obtain ⟨i,i1,i2⟩ := hx
  obtain ⟨j,j1,j2⟩ := hy
  obtain ⟨e,e1,e2,e3⟩ := Straight.plus64 y.addr y.size (by rw [Std.U64.max_eq]; omega)
  obtain ⟨d,d1,d2,d3⟩ := Straight.minus64 e x.addr (by omega)
  refine ⟨⟨x.offset,x.addr,d,core.cmp.impls.OrdU64.max align 1#u64⟩,?_,rfl,rfl,by show d.val = _; omega,rfl⟩
  · unfold note_segment
    refine (Straight.pass (LoopRun.peek i1) _).trans ((Straight.pass (x := UScalar.cast .Usize (i : Std.U32)) rfl _).trans
      ((Straight.pass (fetch i2) _).trans ((Straight.pass (LoopRun.peek j1) _).trans
      ((Straight.pass (x := UScalar.cast .Usize (j : Std.U32)) rfl _).trans ((Straight.pass (fetch j2) _).trans ?_)))))
    simp only [bind_ok,e1,e2,d1,d2,lift,bald_layout_records.NoteSegment.new]

/-- A PT_NOTE segment has the notes `first` to `last`, and one LOAD has all of it at the same distance in the file. -/
structure Gathers (a : BaldStage.Addresses) (after : List Out.Section) (first last : Nat) (s : bald_layout_records.NoteSegment) : Prop where
  finish : s.offset.val + s.size.val ≤ a.finish
  load : ∃ h ∈ a.loads, h.segment.vaddr ≤ s.address.val ∧ s.address.val + s.size.val ≤ h.segment.vaddr + h.segment.filesz ∧
    s.offset.val = h.segment.offset + (s.address.val - h.segment.vaddr)
  each : ∀ k o, first ≤ k → k ≤ last → after[k]? = some o → s.address.val ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ s.address.val + s.size.val

/-- `before` are the sections when they are grouped, and `after` when they have addresses. Each loaded note is in a group.
The sections in `outsecs'` can differ if they have no memory. -/
theorem gathered {before after : List Out.Section} {a : BaldStage.Addresses} {start : Nat} (L : Laid before after a start)
    (p : Placed outsecs order before) {outsecs'} (p' : ∀ (k : Nat) o, after[k]? = some o → Lives o → At outsecs' order k (noted o)) (anchors : Slice Std.I64)
    (starts : Slice (String × Std.U64)) (none_ : starts.val = []) :
    ∃ v, note_groups outsecs order (none,anchors) starts = ok v ∧ (∀ g ∈ v.val, ∃ s, note_segment outsecs' order g = ok s ∧
      Gathers a after g.1.val g.2.1.val s ∧ s.align = core.cmp.impls.OrdU64.max g.2.2 1#u64) ∧ ∀ (k : Nat) o, before[k]? = some o → o.flags.val.testBit 1 → o.sh_type.val = 7 → 0 < o.size.val →
        ∃ g ∈ v.val, g.1.val ≤ k ∧ k ≤ g.2.1.val ∧ g.2.2 = o.align := by
  obtain ⟨v,run,G⟩ := grouped outsecs order p.valid anchors starts none_
  refine ⟨v,run,fun g mem => ?_,fun k o f al ty sz => ?_⟩
  rotate_left
  · obtain ⟨g,m,lo,hi⟩ := G.every k (noted o) (by
      have e := congrArg List.length p
      rw [List.length_map,List.length_map] at e
      rw [e]; exact (List.getElem?_eq_some_iff.mp f).1) (p.at.mpr ⟨o,f,rfl⟩) ⟨UScalar.eq_of_val_eq ty,by
        have : (o.flags &&& 2#u64 != 0#u64) = true := by rw [SectionStep.flag o.flags 2#u64 1 rfl]; exact al
        exact bne_iff_ne.mp this,fun z => by have : o.size.val = 0 := congrArg UScalar.val z; omega⟩
    obtain ⟨x,at_,-,al'⟩ := (G.runs g m).1.each k lo hi
    obtain rfl := at_.unique (p.at.mpr ⟨o,f,rfl⟩)
    exact ⟨g,m,lo,hi,al'.symm⟩
  obtain ⟨R,-⟩ := G.runs g mem
  -- A note and what placement makes of it.
  have one {k : Nat} (lo : g.1.val ≤ k) (hi : k ≤ g.2.1.val) : ∃ o o', before[k]? = some o ∧ after[k]? = some o' ∧
      Note (noted o) ∧ o'.flags = o.flags ∧ o'.sh_type.val = 7 ∧ 0 < o'.size.val ∧ o'.flags.val.testBit 1 := by
    obtain ⟨x,at_,n,-⟩ := R.each k lo hi
    obtain ⟨o,h,rfl⟩ := p.at.mp at_
    have lt : k < after.length := by rw [L.same.1]; exact (List.getElem?_eq_some_iff.mp h).1
    have h' := List.getElem?_eq_getElem lt
    obtain ⟨fl,ty,sz,-⟩ := L.same.2 k o _ h h'
    refine ⟨o,_,h,h',n,fl,by rw [ty]; exact congrArg UScalar.val n.1,?_,?_⟩
    · have : o.size.val ≠ 0 := fun z => n.2.2 (UScalar.eq_of_val_eq z)
      omega
    · rw [fl]
      have : (o.flags &&& 2#u64 != 0#u64) = true :=
        bne_iff_ne.mpr (show o.flags &&& 2#u64 ≠ 0#u64 from n.2.1)
      rwa [SectionStep.flag o.flags 2#u64 1 rfl] at this
  obtain ⟨o,x,h,hx,-,fx,tx,sx,ax⟩ := one (Nat.le_refl _) R.range
  obtain ⟨o₂,y,h₂,hy,-,fy,ty,sy,ay⟩ := one R.range (Nat.le_refl _)
  obtain ⟨load,there,cx,cy⟩ := L.runs _ _ x y R.range hx hy sx sy fun k lo hi => by
    obtain ⟨q,z,e,e',-,fz,tz,-,az⟩ := one lo hi
    refine ⟨z,e',az,by omega,?_⟩
    rw [fz,fx]
    exact access_mask (R.same k g.1.val (noted q) (noted o) lo hi (Nat.le_refl _) R.range (p.at.mpr ⟨q,e,rfl⟩) (p.at.mpr ⟨o,h,rfl⟩))
  have wide := (L.aligned y (List.mem_of_getElem? hy) ay (by omega)).2
  have ahead : x.addr.val ≤ y.addr.val := by
    by_cases e : g.1.val = g.2.1.val
    · rw [e] at hx; obtain rfl := Option.some.inj (hx.symm.trans hy); exact Nat.le_refl _
    · obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨j,rfl⟩ := List.getElem?_eq_some_iff.mp hy
      have := List.pairwise_iff_getElem.mp L.apart _ _ i j (Nat.lt_of_le_of_ne R.range e) ay (by omega) (by omega)
      omega
  obtain ⟨s,made,o1,o2,o3,o4⟩ := spans (outsecs := outsecs') (order := order) (first := g.1) (last := g.2.1) (align := g.2.2)
    (p' _ x hx ⟨ax,fun h => by omega,sx⟩) (p' _ y hy ⟨ay,fun h => by omega,sy⟩) ahead (by show y.addr.val + y.size.val < _; omega)
  have o1 : s.offset = x.offset := o1
  have o2 : s.address = x.addr := o2
  have o3 : s.size.val = y.addr.val + y.size.val - x.addr.val := o3
  refine ⟨s,made,?_,o4⟩
  have low := cx.start
  have low' := cy.start
  have fit := (cx.stored (by omega)).2
  have fit' := (cy.stored (by omega)).2
  have last := (L.files y (List.mem_of_getElem? hy) ay (by omega) sy).2
  have fit₁ := (cy.stored (by omega)).1
  refine ⟨by rw [o1,o3]; omega,⟨load,there,by rw [o2]; exact low,by rw [o2,o3]; omega,by rw [o1,o2]; exact fit⟩,fun k z lo hi f => ?_⟩
  -- The sections come in the order of their addresses.
  have next {i j : Nat} {u w : Out.Section} (le : i ≤ j) (hu : after[i]? = some u) (hw : after[j]? = some w) (au : w.flags.val.testBit 1)
      (tu : u.sh_type.val = 7) (tw : w.sh_type.val = 7) : i = j ∨ u.addr.val + u.size.val ≤ w.addr.val := by
    by_cases e : i = j
    · exact .inl e
    right
    obtain ⟨i',rfl⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨j',rfl⟩ := List.getElem?_eq_some_iff.mp hw
    exact List.pairwise_iff_getElem.mp L.apart _ _ i' j' (Nat.lt_of_le_of_ne le e) au (by omega) (by omega)
  obtain ⟨-,z',-,e',-,-,tz,-,az⟩ := one lo hi
  obtain rfl := Option.some.inj (f.symm.trans e')
  rw [o2,o3]
  constructor
  · rcases next lo hx f az tx tz with e|e
    · subst e; obtain rfl := Option.some.inj (hx.symm.trans f); exact Nat.le_refl _
    · omega
  · rcases next hi f hy ay tz ty with e|e
    · subst e; obtain rfl := Option.some.inj (hy.symm.trans f); omega
    · omega

/-- A PT_NOTE segment ends inside the loaded part of the file. -/
theorem inside {before after : List Out.Section} {a : BaldStage.Addresses} {start : Nat} (L : Laid before after a start)
    (p : Placed outsecs order before) {outsecs'} (p' : Placed outsecs' order after) (anchors : Slice Std.I64)
    (starts : Slice (String × Std.U64)) (none_ : starts.val = []) :
    ∃ v, note_groups outsecs order (none,anchors) starts = ok v ∧ ∀ g ∈ v.val, ∃ s, note_segment outsecs' order g = ok s ∧
      s.offset.val + s.size.val ≤ a.finish := by
  obtain ⟨v,run,each,-⟩ := gathered L p (fun k o f _ => p'.at.mpr ⟨o,f,rfl⟩) anchors starts none_
  exact ⟨v,run,fun g mem => (each g mem).imp fun s h => ⟨h.1,h.2.1.finish⟩⟩

#print axioms gathered
#print axioms inside
end NoteStage

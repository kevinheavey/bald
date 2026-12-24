import LinkReferenceAttributes
import LinkReferenceCoalescing
import LinkReferencePackedProofs

/-! A selected initialization array is a root independently of any
boundary requests. Follow its input type through priority ordering,
the physical output group and the ELF directory. -/
namespace LinkReference.Arrays
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray}
  {f : FileInfo} {s : Section} {inputs : List ByteArray}

theorem selected (ok : prepare r = .ok j) {ms} (archive : r.members = .ok ms)
    (slot : (r.regular ++ ms)[idx]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (selectedFile : some idx ∈ (select j.source.input).map Object.fileSlot)
    (sec : s ∈ f.sections.toList) (nonempty : 0 < s.size) (alloc : s.flags &&& 2 ≠ 0)
    (included : excluded s = false) (array : LinkArrays.isArray s.kind) :
    ∃ p, Origin (r.regular ++ ms) p idx b f s ∧ p.block ∈ j.source.blocks ∧
      (p ∈ j.parts ↔ p.block.object ∈ select j.source.input ∧ p.block.id ∉ discarded j.source.input ∧
        p.block.id ∉ j.source.excluded) :=
  retained_root ok archive slot read selectedFile sec nonempty alloc included
    (by simp [retainedFlag,array]) (.inl (by intro eq; simp [eq,LinkArrays.isArray] at array))

private theorem raw_source {md} (read : readPart idx b .reference f md s = .ok (some (p,[])))
    (evidence : LinkArrays.isArray s.kind ∨ (LinkArrays.family p.name).isSome) :
    ∃ k, LinkArrays.family p.name = some k ∧ (k.kind = s.kind ∨ s.kind = 1 ∧ (LinkArrays.legacy p.name).isSome) ∧
      p.size % 8 = 0 ∧ p.alignment = 8 ∧ p.flags &&& outputMask = 3 ∧ p.zeroFill = false := by
  unfold readPart partFrom at read
  split at read
  · simp [pure,Except.pure] at read
  obtain ⟨name,_,next⟩ := bind_read read
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,types,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  by_cases array : LinkArrays.isArray s.kind
  case neg =>
    have named := evidence.resolve_left array
    change (LinkArrays.family name).isSome = true at named
    obtain ⟨k,family⟩ := Option.isSome_iff_exists.mp named
    have matchType := ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (checked types)).1).1).1).2
    simp [family,array,show (ReadMode.reference == .certificate) = false by rfl,
      LinkLegacy.valid] at matchType
    have notCert : (ReadMode.reference != .certificate) = true := rfl
    refine ⟨k,family,.inr ⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals try simp only [notCert, Bool.true_and]
    all_goals grind
  have kinds := array
  simp [LinkArrays.isArray] at kinds
  have other : s.kind ≠ 1 := by omega
  have file : s.kind ≠ 8 := by omega
  have ok := checked types
  simp [LinkArrays.valid,array,other,file,show (ReadMode.reference == .runtime) = false by rfl,
    show (ReadMode.reference == .picRuntime) = false by rfl,
    show (ReadMode.reference == .pic) = false by rfl,
    show (ReadMode.reference == .certificate) = false by rfl,Option.any_eq_true] at ok
  simp [file,array]
  grind

theorem source (src : Origin inputs p idx b f s)
    (evidence : LinkArrays.isArray s.kind ∨ (LinkArrays.family p.name).isSome) :
    ∃ k, LinkArrays.family p.name = some k ∧ (k.kind = s.kind ∨ s.kind = 1 ∧ (LinkArrays.legacy p.name).isSome) ∧
      p.size % 8 = 0 ∧ p.alignment = 8 ∧ p.flags &&& outputMask = 3 ∧ p.zeroFill = false := by
  obtain ⟨_,_,cs,q,read,rfl⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨k,family,kind,size,alignment,flags,file⟩ := raw_source read evidence
  refine ⟨k,family,kind,size,?_,flags,file⟩
  simp [Part.realign,Part.subAlignment,family,alignment]

private theorem trans (a b c : Part) : byPriority a b → byPriority b c → byPriority a c := by
  simp [byPriority]
  omega

private theorem total (a b : Part) : byPriority a b || byPriority b a := by
  simp [byPriority]
  omega

private theorem plain_filter {p : Part} (plain : isOrderedPart p = false) (ps : List Part) :
    (arrangedInputs ps).filter (joins p) = (prioritize ps).filter (joins p) := by
  have unlinked (q : Part) (same : joins p q) : isOrderedPart q = false :=
    (join_order same).symm.trans plain
  have none : (linkedParts ps).filter (joins p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q mem same
    have flag := (List.mem_filter.mp ((linked_perm ps).mem_iff.mp mem)).2
    rw [unlinked q same] at flag
    contradiction
  rw [arrangedInputs,List.filter_append,none,List.append_nil,plainParts,List.filter_filter]
  apply List.filter_congr
  intro q _
  cases eq : joins p q <;> simp [*]

/-- One class, in nondecreasing numeric order. Even when two different
names have equal priority the inputs appear in their original order. -/
theorem ordered {ps : List Part} (mem : p ∈ ps) (fits : packable p) (plain : isOrderedPart p = false) :
    ∃ g ∈ ordinary ps, joins p g.first ∧
      g.parts = (prioritize ps).filter (joins p) ∧
      g.parts.Pairwise (fun a b => LinkArrays.order a.name ≤ LinkArrays.order b.name) ∧
      ∀ a b, [a,b].Sublist ps → joins p a → joins p b →
        LinkArrays.order a.name = LinkArrays.order b.name → [a,b].Sublist g.parts := by
  have hit : (prioritize ps).filter (joins p) ∈
      ((ordinary ps).filter fun g => joins p g.first).map Group.parts := by
    rw [coalesced mem fits,plain_filter plain]
    exact List.mem_cons_self
  obtain ⟨g,gm,same⟩ := List.mem_map.mp hit
  obtain ⟨inside,first⟩ := List.mem_filter.mp gm
  refine ⟨g,inside,first,same,?_,?_⟩
  · rw [same]
    have sorted := List.pairwise_mergeSort trans total ps
    simpa [prioritize,byPriority] using sorted.filter (joins p)
  intro a b pair left right eq
  rw [same]
  have kept := List.pair_sublist_mergeSort trans total
    (show byPriority a b by simp [byPriority,eq]) pair
  simpa [left,right,prioritize] using kept.filter (joins p)

theorem group {ps : List Part} {g : Packing.Group} (m : g ∈ gather ps) :
    g.padding = [] ∧ g.name = LinkArrays.canonical g.first.name ∧
    ∀ a ∈ g.parts, LinkArrays.canonical a.name = g.name := by
  match ps with
  | [] => simp [gather] at m
  | a :: xs =>
    rw [gather] at m
    rcases List.mem_cons.mp m with rfl | tail
    · refine ⟨rfl,rfl,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rfl
      have hit := (List.mem_filter.mp rest).2
      simp only [joins,Bool.and_eq_true,beq_iff_eq] at hit
      exact hit.1.1.2.symm
    exact group tail
termination_by ps.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem canonical (n : List Nat) : LinkArrays.family (LinkArrays.canonical n) = LinkArrays.family n := by
  have named (k : LinkArrays.Family) : LinkArrays.family k.name = some k := by cases k <;> decide
  cases e : LinkArrays.family n <;> simp [LinkArrays.canonical,LinkArrays.rename,e,named]

/-- Scripted arrays can reorder the pointers, while preserving the
same family, name and lack of padding as an ordinary packed output. -/
theorem typed {g : Packing.Group} {k : LinkArrays.Family} (ok : prepare r = .ok j)
    (mem : g ∈ (design j).groups) (inside : p ∈ g.parts)
    (family : LinkArrays.family p.name = some k) :
    g.padding.all (· == 0) ∧ g.name = k.name ∧
    ∀ q ∈ g.parts, LinkArrays.family q.name = some k := by
  cases script : j.options.script with
  | none =>
    simp only [design,proposed,script,ordinary] at mem
    obtain ⟨padding,_,all⟩ := group ((List.mergeSort_perm _ _).mem_iff.mp mem)
    have name := (all p inside).symm
    refine ⟨by simp [padding],by simpa [LinkArrays.canonical,LinkArrays.rename,family] using name,?_⟩
    intro q m
    rw [← canonical,all q m,name,canonical,family]
  | some src =>
    obtain ⟨plan,pass⟩ := Option.isSome_iff_exists.mp (supported ok).2.1.2.2.1
    simp only [design,pass] at mem
    rw [proposed,script] at pass
    simp only [ScriptLayout.plan,Relr.Dynamic.Script.bind_ok] at pass
    obtain ⟨_,_,_,_,_,_,_,_,_,arrays,eq⟩ := pass
    cases eq
    obtain ⟨typed,_⟩ := (Bool.and_eq_true ..).mp (Relr.Dynamic.Script.guard_ok arrays)
    obtain ⟨valid,_⟩ := (Bool.and_eq_true ..).mp typed
    have uniform := List.all_eq_true.mp valid g mem
    unfold ScriptArrays.uniform at uniform
    obtain ⟨members,shape⟩ := (Bool.and_eq_true ..).mp uniform
    have same := (eq_of_beq (List.all_eq_true.mp members p inside)).symm.trans family
    simp only [same,Bool.and_eq_true,beq_iff_eq] at shape
    exact ⟨shape.2,shape.1,fun q h => (eq_of_beq (List.all_eq_true.mp members q h)).trans same⟩

/-- Read sh_type, sh_entsize and the name of the slot actually used for
this input. Numbered members and default members share a typed row. -/
theorem header {out : ByteArray} {slot : Slot}
    (ok : prepare r = .ok j) (image : Executable j out)
    (m : slot ∈ slots j) (src : Origin inputs slot.part idx b f s) (array : LinkArrays.isArray s.kind) :
    let i := slot.index + 1
    let h := OutputTables.allocatedHeader (Packing.linkedRow (outputs j) 0 slot.output)
    readHeader out (outputTables j).decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment) ∧
      h.name = LinkArrays.canonical slot.part.name ∧ h.kind = s.kind ∧
      h.stride = 8 ∧ h.flags = 3 ∧ 8 ≤ h.alignment := by
  intro i h
  have inPlan : slot.output.placed.group ∈ (design j).groups := by
    rw [← output_groups]
    exact List.mem_map_of_mem (List.mem_of_getElem? (slot_section m).1)
  obtain ⟨k,family,kind,_,align,flags,init⟩ := source src (.inl array)
  have kind := kind.resolve_right (by rintro ⟨eq,_⟩; simp [LinkArrays.isArray,eq] at array)
  obtain ⟨_,name,all⟩ := typed ok inPlan (slot_member m) family
  have same : slot.output.row.array = some k := all _ List.mem_cons_self
  obtain ⟨read,code,attrs,bound,_⟩ := packed_section ok image m
  refine ⟨read,?_,?_,?_,attrs.trans flags,?_⟩
  · change slot.output.placed.group.name = LinkArrays.canonical slot.part.name
    simpa [LinkArrays.canonical,LinkArrays.rename,family] using name
  · have noNote : slot.part.note = false := by
      rw [(attributes src).note]
      simp only [beq_eq_false_iff_ne]
      intro eq
      simp [eq,LinkArrays.isArray] at array
    simpa [init,same,LinkArrays.code,kind,noNote] using code
  · simp only [h,OutputTables.allocatedHeader,linkedRow,same]
    rfl
  simp [align] at bound
  exact bound

end LinkReference.Arrays

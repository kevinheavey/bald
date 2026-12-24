import LinkReferenceArrayImage

/-! Account for every pointer in a selected GNU-style callback list.
The RELA table can be in any order. The positions of its writes in
the original section determine the reversed order in memory. -/
namespace LinkReference.Arrays
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects LinkLayout
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {inputs : List ByteArray} {idx : Nat} {b : ByteArray} {f : FileInfo} {s : Section}
  {p : Part} {j : Job} {l : Layout} {out : ByteArray}

theorem legacy_format (src : Origin inputs p idx b f s) (kind : s.kind = 1)
    (applies : (LinkArrays.family p.name).isSome ∨ LinkLegacy.reversed b f s) :
    s.size % 8 = 0 ∧
    p.block.retain ∧ ((rowOffsets f s).map (fun pos => number b pos 8)).Perm
        ((List.range (s.size / 8)).map (· * 8)) ∧
    ∀ pos ∈ rowOffsets f s, number b (pos+8) 4 = 1 ∧ number b (pos+12) 4 ≠ 0 ∧
      LinkLegacy.destination b f s pos = s.size - 8 - number b pos 8 := by
  obtain ⟨md,parsed,cs,q,read,rfl⟩ := src.2.2.2.2.2.2.2.1
  have strings := metadata_names parsed
  unfold readPart partFrom at read
  split at read
  · simp [pure,Except.pure] at read
  obtain ⟨name,spelling,next⟩ := bind_read read
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,types,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  have spell : nameAt b md.strings (number b (number b 40 8 + 64*s.index) 4) = .ok name := by
    rw [Nat.mul_comm 64]
    exact spelling
  have family : (LinkArrays.family name).isSome := by
    rcases applies with family | rev
    · exact family
    simp only [LinkLegacy.reversed,strings,spell,Except.toOption,Option.any,
      Bool.and_eq_true] at rev
    have legacy : (LinkArrays.legacy name).isSome := rev.2
    unfold LinkArrays.family LinkArrays.classify
    cases modern : LinkArrays.modern name <;> simp [legacy]
  have format := ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (checked types)).1).1).1).2
  obtain ⟨k,family⟩ := Option.isSome_iff_exists.mp family
  simp only [family,kind,LinkArrays.isArray,
    show (ReadMode.reference == .certificate) = false by rfl,
    show (1 == 14) = false by decide,show (1 == 15) = false by decide,
    show (1 == 16) = false by decide,Option.isNone_some,Bool.false_or] at format
  simp only [LinkLegacy.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at format
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨legacy,_⟩,_⟩,flags⟩,positive⟩,size⟩,_⟩,_⟩,_⟩,_⟩,rows⟩,sort⟩ := format
  have offsets : ((rowOffsets f s).map fun pos => number b pos 8).Perm
      ((List.range (s.size / 8)).map (· * 8)) := by
    rw [← sort]
    exact (List.mergeSort_perm ..).symm
  refine ⟨size,?_,offsets,?_⟩
  · change (retainedFlag s || (true && (LinkArrays.legacy name).isSome) ||
      (true && startup name s.flags && number b 18 2 == 62)) = true
    simp [legacy]
  have access : s.flags &&& 7 = 3 := by
    rw [← show 0x10000087 &&& 7 = 7 by decide,← Nat.and_assoc,flags]
    decide
  intro pos m
  have row := List.all_eq_true.mp rows pos m
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at row
  refine ⟨row.1,row.2,?_⟩
  have e := offsets.mem_iff.mp (List.mem_map_of_mem m)
  obtain ⟨i,n,eq⟩ := List.mem_map.mp e
  have bound := List.mem_range.mp n
  simp [LinkLegacy.destination,LinkLegacy.reversed,row.1,kind,access,strings,spell,Except.toOption,Option.any,legacy]
  omega

theorem legacy_entries (src : Origin inputs p idx b f s) (kind : s.kind = 1)
    (family : (LinkArrays.family p.name).isSome) :
    p.block.retain ∧ ((rowOffsets f s).map (fun pos => number b pos 8)).Perm
        ((List.range (s.size / 8)).map (· * 8)) ∧
    ∀ pos ∈ rowOffsets f s, number b (pos+8) 4 = 1 ∧ number b (pos+12) 4 ≠ 0 ∧
      LinkLegacy.destination b f s pos = s.size - 8 - number b pos 8 :=
  (legacy_format src kind (.inl family)).2

theorem legacy_callback (src : Origin inputs p idx b f s) (kind : s.kind = 1)
    (family : (LinkArrays.family p.name).isSome) (scope : Supported j)
    (file : SectionBounds.Loaded j l out) (live : p.block ∈ kept j.source (oracle j.source.input))
    {pos : Nat} (slot : pos ∈ rowOffsets f s) :
    let i := number b (pos+12) 4
    ∃ sym, f.symbols[i]? = some sym ∧
      let key := if sym.binding = 0 then localKey idx i else LinkObjects.key sym.name
      let addr := ((lookup j.source.input key).map (target l)).getD 0
      let addend := signed64 (number b (pos+16) 8)
      memory out ((atId l p.block.id).address + (s.size - 8 - number b pos 8)) 8 =
        (Relr.octets 8 (Form.wide.bits ((addr : Int) + addend))).map some := by
  obtain ⟨code,nonzero,dest⟩ := (legacy_entries src kind family).2.2 pos slot
  rw [← dest]
  exact callback_at src (.inr family) scope file live slot code nonzero

end LinkReference.Arrays

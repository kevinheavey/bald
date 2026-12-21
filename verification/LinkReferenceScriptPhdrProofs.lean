import LinkReferenceScriptPhdrAudit

/-! Connect inherited names to program table slots read from the
completed executable and the loader contract for every contribution. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Dynamic Relr.Elf Relr.Mapping

set_option maxRecDepth 4096
variable {s : Spec} {xs : List Span} {j : Job} {machine flags : Nat} {b : ByteArray}

theorem count (s : Spec) (xs : List Span) : (table s xs).length = s.decls.length := by
  simp [table,headers,declared_count]

/-- Recovering coordinates can only attach the anchor addresses and
inherited tags of this very script. It preserves every declaration. -/
theorem recovered {u : Spec} (ok : recover s j b = .ok (u,xs)) :
    u.decls = s.decls ∧ ∃ src p, j.options.script = some src ∧
      Packing.ScriptLayout.replay src j (tableSize s.decls (some b)) = some p ∧
      u = s.locate p (hasAttributes s.decls b) := by
  unfold recover at ok
  split at ok <;> try contradiction
  rename_i src source
  split at ok <;> try contradiction
  rename_i p plan
  obtain ⟨_,_,done⟩ := bind_read ok
  cases done
  exact ⟨rfl,src,p,source,plan,rfl⟩

theorem named_load (ok : Valid s xs) {x : Span} (mem : x ∈ xs) :
    ∃ (i : Nat) (d : Region.Decl) (h : Region.Header) (tags : List String), s.decls[i]? = some d ∧ (table s xs)[i]? = some (program h) ∧
      (x.output,tags) ∈ Region.tagged [] (xs.map Span.output) ∧ d.name ∈ tags ∧
      d.kind = 1 ∧ d.flags = x.perm ∧ Covers h x := by
  obtain ⟨⟨i,d,h⟩,index,assigned,cover⟩ := ok.1 x mem
  obtain ⟨kind,flags,_⟩ := ok.2 (i,d,h) index
  obtain ⟨tags,selected,member,_⟩ := (Region.membership ..).mp assigned
  obtain ⟨bound,pair⟩ := List.mem_indexed index
  rw [List.getElem_zip] at pair
  have current := Prod.mk.inj pair
  refine ⟨i,d,h,tags,?_,?_,selected,member.1,kind.trans cover.1,flags.trans cover.2.1,cover⟩
  · exact List.getElem?_eq_some_iff.mpr ⟨_,current.1.symm⟩
  · have e : (headers s xs)[i]? = some h := List.getElem?_eq_some_iff.mpr ⟨_,current.2.symm⟩
    rw [table,List.getElem?_map,e]
    simp

theorem readback {ps : List Program}
    (ok : (image s j ps machine flags).dir.Present b) : loads b = ps := by
  let t := tables s j
  apply read_programs (osabi := t.osabi) (entryPoint := target (placement s j) j.start) (off := t.shoff)
    (count := t.allocated.length+4) (machine := machine) (flags := flags)
  intro c m
  exact ok.2 c (List.mem_append_left _ m)

theorem prepared {x : Runtime.Image} (ok : prepare s j machine flags = .ok x) :
    Valid s (packed s j) ∧ x = image s j (table s (packed s j)) machine flags := by
  unfold prepare at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,verified,ok⟩ := bind_read ok
  cases ok
  exact ⟨of_decide_eq_true (checked verified),rfl⟩

theorem link_checked (ok : link s j machine flags = .ok b) : check s j machine flags b := by
  unfold link at ok
  obtain ⟨x,ready,ok⟩ := bind_read ok
  split at ok
  · rename_i out encoded
    obtain ⟨_,safe,ok⟩ := bind_read ok
    cases ok
    rw [check,ready]
    exact (Bool.and_eq_true ..).mpr ⟨Runtime.Image.roundTrip encoded,checked safe⟩
  · contradiction

theorem implements (ok : check s j machine flags b) :
    Implements j (placement s j) b machine ∧ loads b = table s (packed s j) ∧ Valid s (packed s j) := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i x ready
    obtain ⟨valid,rfl⟩ := prepared ready
    obtain ⟨checked,mapping⟩ := (Bool.and_eq_true ..).mp ok
    obtain ⟨present,emitted⟩ := (Bool.and_eq_true ..).mp checked
    exact ⟨⟨of_decide_eq_true mapping,(validateAt_iff ..).mp emitted⟩,
      readback (of_decide_eq_true present),valid⟩

theorem published (ok : check s j machine flags b) {x : Span} (mem : x ∈ packed s j) :
    ∃ (i : Nat) (d : Region.Decl) (h : Region.Header) (tags : List String), s.decls[i]? = some d ∧ (loads b)[i]? = some (program h) ∧
      (x.output,tags) ∈ Region.tagged [] ((packed s j).map Span.output) ∧ d.name ∈ tags ∧
      d.kind = 1 ∧ d.flags = x.perm ∧ Covers h x := by
  obtain ⟨_,rows,valid⟩ := implements ok
  rw [rows]
  exact named_load valid mem


/-- A segment AT override is recovered from the encoded ELF
program header, including when the section directory is absent.
It leaves virtual addresses and file translations unchanged. -/
theorem physical_address (ok : check s j machine flags b) {i d h}
    (member : (i,d,h) ∈ slots s (packed s j)) (load : d.kind = 1) :
    ∃ p, (loads b)[i]? = some p ∧ (∀ a ∈ d.addr, p.physical = a) ∧
      p.segment.vaddr = h.v ∧ p.segment.offset = h.f := by
  obtain ⟨_,rows,valid⟩ := implements ok
  obtain ⟨kind,_,placed⟩ := valid.2 _ member
  have typ : h.kind = 1 := kind.symm.trans load
  obtain ⟨bound,pair⟩ := List.mem_indexed member
  rw [List.getElem_zip] at pair
  have e : (headers s (packed s j))[i]? = some h :=
    List.getElem?_eq_some_iff.mpr ⟨_,(Prod.mk.inj pair).2.symm⟩
  refine ⟨program h,by simp [rows,table,e],?_⟩
  simpa [program,typ,stackKind] using (placed load).2.1

/-- Read every byte of a declared output through PT_LOAD, even when
the address lies between two inputs or after the last one. -/
theorem loaded_output (ok : check s j machine flags b) {x : Span} (mem : x ∈ packed s j)
    {k : Nat} (inside : k < x.output.size) :
    let addr := x.output.pos.v + k
    if x.output.nobits then
      offsetOf (segments b) addr = none ∧ loadedByte (segments b) (bytes b) addr = some 0
    else
      offsetOf (segments b) addr = some (x.output.pos.f + k) ∧
        loadedByte (segments b) (bytes b) addr = some (bytes b (x.output.pos.f + k)) := by
  obtain ⟨i,_,h,_,_,row,_,_,_,_,kind,_,_,lo,hi,_,file⟩ := published ok mem
  have contains : (program h).segment ∈ segments b :=
    List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨i,row⟩)
  have region : (⟨1,h.f,h.v,h.bytes,h.mem⟩ : Segment) ∈ segments b := by
    simpa [program,kind,stackKind] using contains
  have good := mapped (implements ok).1.1
  dsimp only
  split
  · rename_i zero
    rw [ite_eq_left zero] at file
    exact bss good region rfl (Nat.le_trans file (Nat.le_add_right ..))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) hi) _
  · rename_i backed
    rw [ite_eq_right backed] at file
    apply loaded_range good _ (bytes b) k inside
    exact (certified_iff good).mpr ⟨_,region,rfl,lo,by dsimp only; omega,file.1,file.2.symm⟩

end LinkReference.ScriptPhdr

import LinkReferenceArchAuditProofs

/-! The static instruction backends and the external audits share
a single loader-facing conclusion. A constructor supplies it from
the directory and field writer proofs, without calling an audit. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Mapping

structure Loaded (arch : Backend) (j : Job) (l : Layout) (b : ByteArray) : Prop where
  machine : number b 18 2 = arch.machine
  flags : number b 48 4 = arch.flags
  aligned : number b 24 8 % arch.ialign = 0
  start : number b 24 8 = target l j.start
  executable : ∃ h ∈ loads b, h.segment.kind = 1 ∧ h.flags = 5 ∧
    h.segment.vaddr ≤ number b 24 8 ∧ number b 24 8 < h.segment.vaddr + h.segment.filesz
  fields : ∀ s ∈ sites j.source (oracle j.source.input),
    let f := place l (oracle j.source.input) s
    mapRange (segments b) b.size f.place f.width = some f.file ∧
    memory b f.place f.width = f.write.bytes.map some
  zeroes : ∀ p ∈ j.parts, p.zeroFill = true → ∀ i < p.size,
    let a := (atId l p.block.id).address + i
    offsetOf (segments b) a = none ∧ loadedByte (segments b) (bytes b) a = some 0

variable {p : InputPlan} {j : Job} {l : Layout} {b : ByteArray}

theorem loaded {arch} (ok : Audit.Accepts arch j l b) : Loaded arch j l b := by
  obtain ⟨scope,map,flags,aligned,valid⟩ := ok
  have contract : Implements j l b arch.machine := ⟨map,valid⟩
  exact ⟨map.1.2.2.1,flags,aligned,map.1.2.2.2.2.1,executable_entry contract scope,
    fun _ live => LinkReference.loaded contract scope live,
    fun _ part z _ inside => zero_loaded contract part z inside⟩

/-- A load past EOF without a BSS owner must be empty.
Deleting it cannot affect translation of a field or the byte at any
virtual address. Mapping.past_bss covers the other case. -/
theorem empty_tail {arch pre post} {h : Program} (ok : Audit.Accepts arch j l b)
    (split : loads b = pre ++ h :: post) (load : h.segment.kind = 1)
    (past : b.size < h.segment.offset + h.segment.filesz) (unowned : ¬ WideBss j l (Packing.ScriptLayout.tableSize b) h)
    (alone : ¬ TailBss b.size j l (Packing.ScriptLayout.tableSize b) h) :
    h.segment.offset = up b.size ∧ h.segment.vaddr % page = 0 ∧
    h.segment.filesz = 0 ∧ h.segment.memsz = 0 ∧
    ∀ a n, let rest := (pre ++ post).map Program.segment
      offsetOf (segments b) a = offsetOf rest a ∧
      mapRange (segments b) b.size a n = mapRange rest b.size a n ∧
      loadedByte (segments b) (bytes b) a = loadedByte rest (bytes b) a := by
  have mem : h ∈ loads b := by rw [split]; simp
  obtain ⟨extent,_,_,aligned,_⟩ := (ok.2.1.2.2.1 h mem).2.2.2 load
  obtain ⟨empty,forms,_⟩ := extent.resolve_left (Nat.not_le.mpr past)
  obtain ⟨absent,off⟩ := forms.resolve_right (fun e => e.elim unowned alone)
  refine ⟨off,aligned.symm.trans ?_,empty,absent,?_⟩
  · rw [off]
    exact (up_spec _).2.2
  intro a n
  simp only [segments,split,List.map_append,List.map_cons]
  exact empty_load empty absent _

/-- A PC-relative word in an accepted image includes its field's
address in the decoded value. This also applies to frame records. -/
theorem pc32_read {arch} {r : Fixup} (ok : Audit.Accepts arch j l b)
    (mem : r.field .pc32 ∈ sites j.source (oracle j.source.input)) :
    let file := (atId l r.owner).file + r.offset
    mapRange (segments b) b.size (r.place j l) 4 = some file ∧
    (Form.signed.extend (number b file 4) + ↑(r.place j l)) % modulus =
      r.destination j l % modulus := by
  have valid := ok.2.2.2.2
  refine ⟨((loaded ok).fields _ mem).1,?_⟩
  rw [Fixup.destination,Fixup.winner,lookup_oracle]
  simpa only [LinkLayout.loaded,place,Fixup.field,Field.width,Kind.form,Form.decode_signed,
    Field.base,Form.width,Fixup.place,number,observed,targetFor,Kind.isSize,Bool.false_eq_true,↓reduceIte] using
    LinkLayout.loaded_ok valid.valid (valid.field mem)

/-- The encoder's signed range check strengthens modular readback to
integer equality, including negative offsets and explicit addends. -/
theorem relative_read {arch writes} {r : Fixup} (ok : Audit.Accepts arch j l b)
    (enc : r.relative32 j l = .ok writes)
    (live : ∀ s ∈ writes, s ∈ sites j.source (oracle j.source.input)) :
    let file := (atId l r.owner).file + r.offset
    mapRange (segments b) b.size (r.place j l) 4 = some file ∧
    Form.signed.extend (number b file 4) + ↑(r.place j l) = r.destination j l := by
  obtain ⟨_,bound,done⟩ := bind_read enc
  cases done
  have mem := live (r.field .pc32) (by simp)
  have valid := ok.2.2.2.2
  have raw : number b ((atId l r.owner).file + r.offset) 4 =
      Form.signed.bits (r.destination j l - ↑(r.place j l)) := by
    rw [Fixup.destination,Fixup.winner,lookup_oracle]
    exact LinkLayout.raw_ok valid.valid (valid.field mem)
  refine ⟨((loaded ok).fields _ mem).1,?_⟩
  rw [raw]
  simp [need] at bound
  simp [Form.bits,Form.width,Form.extend]
  split <;> omega

/-- In an RV64 table produced for an absent weak function the
signed PLT32 word is the addend, regardless of the load address. -/
theorem weak_plt32_read {arch align rs writes} {r : Fixup} (ok : Audit.Accepts arch j l b)
    (kind : r.code = 59) (weak : RiscV.unresolvedWeak j r)
    (enc : RiscV.encode align j rs r l = .ok writes)
    (live : ∀ s ∈ writes, s ∈ sites j.source (oracle j.source.input)) :
    let file := (atId l r.owner).file + r.offset
    mapRange (segments b) b.size (r.place j l) 4 = some file ∧
    Form.signed.extend (number b file 4) = r.addend := by
  have relative : (r.withBase (r.place j l)).relative32 j l = .ok writes := by
    simpa [RiscV.encode,kind,weak] using enc
  obtain ⟨mapped,value⟩ := relative_read ok relative live
  refine ⟨mapped,?_⟩
  simp [Fixup.withBase,Fixup.destination,Fixup.winner,Fixup.key,Fixup.place] at value
  omega

/-- A checked GOTPCREL32 or GOT32_PCREL row recovers the address
of the selected slot even when its addend points outside that slot. -/
theorem slot_relative_read {arch writes} {r : Fixup} (ok : Audit.Accepts arch j l b)
    (enc : r.slotRelative j l = .ok writes)
    (live : ∀ s ∈ writes, s ∈ sites j.source (oracle j.source.input)) :
    ∃ slot, r.slot j l = .ok slot ∧
      let file := (atId l r.owner).file + r.offset
      mapRange (segments b) b.size (r.place j l) 4 = some file ∧
      Form.signed.extend (number b file 4) + ↑(r.place j l) - r.addend = slot := by
  obtain ⟨slot,found,word⟩ := bind_read enc
  obtain ⟨mapped,value⟩ := relative_read ok word live
  refine ⟨slot,found,mapped,?_⟩
  simp [Fixup.withBase,Fixup.destination,Fixup.winner,Fixup.key,Fixup.place] at value
  unfold Fixup.place
  omega

theorem audited {stripped} (ok : audit p b stripped = .ok (j,l)) : Loaded p.arch j l b :=
  loaded (Audit.accepted ok).1

theorem finished (ok : p.finish = .ok j) :
    p.arch.relocate p.job p.rows = .ok j ∧
    target (layout j) j.start % p.arch.ialign = 0 ∧ Supported j := by
  cases p with
  | mk arch initial rows frames =>
    obtain ⟨final,relocated,more⟩ := bind_read ok
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨_,align,done⟩ := bind_read more
    split at done
    · cases done
      exact ⟨relocated,beq_iff_eq.mp (checked align),by assumption⟩
    · cases done

theorem acceptable (plan : p.finish = .ok j)
    (cert : Executable j b p.arch.machine p.arch.flags) :
    Audit.Accepts p.arch j (layout j) b := by
  obtain ⟨_,align,scope⟩ := finished plan
  have flags : number b 48 4 = p.arch.flags :=
    headRead (c := ⟨48,4,p.arch.flags⟩) cert (by simp [elfHeader])
  exact ⟨scope,(implements cert scope).1,flags,by rw [entry cert]; exact align,cert.2⟩

theorem checked_image {x : Runtime.Image} (plan : p.image = .ok x) (ok : x.check b = true) :
    ∃ out, p.finish = .ok out ∧ Loaded p.arch out (layout out) b := by
  obtain ⟨out,done,last⟩ := bind_read plan
  cases last
  simp only [Runtime.Image.check,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff] at ok
  exact ⟨out,done,loaded (acceptable done ok)⟩

theorem linked (ok : p.link = .ok b) :
    ∃ out, p.finish = .ok out ∧ p.arch.relocate p.job p.rows = .ok out ∧
      (image p.arch out).encode = some b ∧ (image p.arch out).check b = true ∧
      Loaded p.arch out (layout out) b := by
  obtain ⟨out,done,next⟩ := bind_read ok
  cases file : (image p.arch out).encode with
  | none => rw [file] at next; cases next
  | some bytes =>
    rw [file] at next
    cases next
    exact ⟨out,done,(finished done).1,file,Runtime.Image.roundTrip file,
      loaded (acceptable done (Runtime.Image.correct file))⟩

end LinkReference.Arch

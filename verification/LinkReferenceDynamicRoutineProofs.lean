import LinkReferenceDynamicPackProofs
import LinkReferenceDynamicRoutines

/-! Each fragment is an ordered list of calls. Placement changes
neither its bytes nor the executable padding between contributions. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects Relr.Store Relr.Dynamic.Dir

theorem completeCalls {b : ByteArray} {f : FileInfo} {s : Section}
    (ok : startupCalls b f s = true) :
    let rows := LinkObjects.rowOffsets f s
    s.size = 5 * rows.length ∧
    ∀ i < s.size / 5, ∃ p, rows[i]? = some p ∧
      number b p 8 = 5*i+1 ∧ number b (s.start+5*i) 5 = 0xe8 ∧
      (number b (p+8) 4 = 2 ∨ number b (p+8) 4 = 4) := by
  simp only [startupCalls,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  intro rows
  have size : s.size = 5 * rows.length := ok.1.1.2
  refine ⟨size,fun i hi => ?_⟩
  have lt : i < rows.length := by omega
  have idx : (i,rows[i]) ∈ rows.indexed :=
    List.mk_mem_indexed_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  have h := (ok.2 _ idx).1
  exact ⟨rows[i],List.getElem?_eq_getElem lt,h.1.1,h.1.2,by simpa using h.2⟩

variable {files : List ObjectFile} {parts : List LinkObjects.Part}
  {t u : Text} {tag : Nat}

/-- A single stack frame spans the input-order concatenation. The
unaltered bytes include prior text, the two ends and every NOP gap. -/
theorem appended (ok : appendRoutine files t tag parts = .ok u)
    (present : parts ≠ []) (size : t.group.piece.content.length = t.group.piece.sec.size) :
    let p := t.group.piece
    let start := p.sec.size + prologue.length
    let slots := Packing.place start parts []
    let n := Packing.finish start parts []
    let base := p.content ++ prologue ++ List.replicate (n-start) 0x90 ++ epilogue
    u.group.slots = t.group.slots ++ slots ∧ slots.map Packing.Piece.part = parts ∧
    u.routines = t.routines ++ [(tag,⟨p.sec.size,slots.flatMap fieldsOf⟩)] ∧
    u.group.piece.content.length = n + epilogue.length ∧
    (∀ i < base.length, (∀ y ∈ slots, i < y.addr ∨ y.stop ≤ i) →
      u.group.piece.content[i]? = base[i]?) ∧
    ∀ y ∈ slots, start ≤ y.addr ∧ y.stop ≤ n ∧
      y.addr % max 1 y.part.alignment = 0 ∧
      u.group.piece.align % max 1 y.part.alignment = 0 ∧
      ∃ f s, files[y.part.block.id/LinkIndex.stride]? = some f ∧
        f.info.sections[y.part.block.id%LinkIndex.stride]? = some s ∧
        ∀ i < y.part.size, u.group.piece.content[y.addr+i]? = some (bytes f.data (s.start+i)) := by
  intro p start slots n base
  have boundSize : start ≤ n := Packing.advances ..
  have len : base.length = n + epilogue.length := by
    simp only [base,List.length_append,List.length_replicate]
    change p.content.length = p.sec.size at size
    change p.sec.size + prologue.length ≤ n at boundSize
    omega
  unfold appendRoutine at ok
  simp only [List.isEmpty_iff,present,↓reduceIte] at ok
  obtain ⟨_,compat,ok⟩ := bound ok
  obtain ⟨ws,copied,ok⟩ := bound ok
  cases ok
  simp [need] at compat
  refine ⟨rfl,Packing.preserved ..,rfl,?_,?_,?_⟩
  · change (patched base ws).length = _
    simpa only [patched,read_length] using len
  · intro i hi away
    change (patched base ws)[i]? = _
    have frame := Relr.Store.frame (fun k => base.getD k 0) ws i (by
      intro w hw
      obtain ⟨x,hx,copy⟩ := copiedFrom copied hw
      rw [(copyBytes copy).1,(copyBytes copy).2.1]
      exact away x hx)
    rw [patched,List.getElem?_eq_getElem (by simpa using hi),read_at,Nat.zero_add,frame]
    simp [List.getD,hi]
  · intro y hy
    obtain ⟨lo,hi,aligned⟩ := Packing.aligned hy
    obtain ⟨w,hw,stored⟩ := installed (fun i => base.getD i 0) copied (Packing.disjoint ..) hy
    obtain ⟨atPos,length,f,s,file,sec,raw⟩ := copyBytes hw
    refine ⟨lo,hi,aligned,compat.2 y hy,f,s,file,sec,?_⟩
    intro i lt
    have inside : i < w.bytes.length := by omega
    have literal := congrArg (fun xs => xs[i]?) (stored.trans raw)
    rw [List.getElem?_eq_getElem (by simpa using inside),read_at,
      List.getElem?_eq_getElem (by simpa [← raw] using inside),read_at,atPos] at literal
    change (patched base ws)[y.addr+i]? = _
    have stop : y.addr+y.part.size ≤ n := hi
    rw [patched,List.getElem?_eq_getElem (by rw [read_length]; omega),read_at,Nat.zero_add]
    exact literal

end LinkReference.Dynamic.Batch

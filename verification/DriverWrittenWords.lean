import DriverStaticProtection
import ShortImageProofs

/-! The written words check of Stage.contents on the static branch of
File.open. Neither symbol ownership nor the names of the table bounds
enter this check. -/
namespace SystemLink.Meaning.DriverWrittenWords
open Case DriverStaticProtection

variable {c : Case} {b : ByteArray} {first stop : Nat}

private theorem reader {f : File} (opened : File.open b (some (first,stop)) = .ok f) :
    Short.Reads b f.view ∧ Short.Started b first stop f.view := by
  unfold File.open at opened
  split at opened
  · rename_i v read
    cases opened
    exact Short.view_reads read
  · cases opened

/-- For resolver records the addend is unrestricted. Without dynamic
tags, permission for a whole word and a valid symbol index are exact. -/
theorem resolver_iff (opened : File.open b (some (first,stop)) = .ok c.file)
    (codes : ∀ e ∈ c.view.entries, e.code = 37) :
    (c.fillable && c.bindable && c.counted && c.answerable) = true ↔
      ∀ e ∈ c.view.entries, Writable c e ∧ (e.row = 0 ∨ e.row < c.places.count) := by
  obtain ⟨reads,started⟩ := reader opened
  have tags : c.view.tags = [] := started.tags
  have arch : c.view.machine = .x86 := reads.machine
  have binds : c.bindable = true := by
    rw [bindable,tags,arch]
    have adds : (c.view.entries.all fun e =>
        ![some .jump,some .slot,some .module].contains (Machine.x86.request e.code) ||
          e.addend == 0) = true := by
      rw [List.all_eq_true]
      intro e mem
      rw [codes e mem]
      rfl
    rw [adds]
    simp
  have count : c.counted = true := by rw [counted,tags]; rfl
  rw [binds,count]
  simp only [Bool.and_true,Bool.and_eq_true,fillable,tags,List.lookup_nil,Option.isSome_none,
    Option.getD_none,show (0 &&& 4 != (0 : Nat)) = false by decide,Bool.false_or,
    answerable,List.all_eq_true]
  rw [← forall_and]
  apply forall_congr'
  intro e
  rw [← forall_and]
  apply forall_congr'
  intro mem
  have width : c.view.written c.bytes e = 8 := by rw [View.written,arch,codes e mem]; rfl
  rw [width,codes e mem]
  simp [View.allows,Writable,List.any_eq_true,List.contains_eq_mem,and_assoc]

/-- Read r_info as a whole: 37 selects IRELATIVE with symbol zero.
R_NONE padding is discarded by the reader. The load may include BSS. -/
def Rows (b : ByteArray) (first stop : Nat) : Prop :=
  ∀ off, Relr.Mapping.mapRange ((Short.headers b).map Short.Header.segment)
      b.size first (stop-first) = some off →
    ∀ i < (stop-first)/24, let p := off+24*i
      Short.num b (p+8) 8 % 2^32 ≠ 0 →
      Short.num b (p+8) 8 = 37 ∧ ∃ h ∈ Short.loads b,
        h.flags &&& 2 = 2 ∧ h.address ≤ Short.num b p 8 ∧
          Short.num b p 8 + 8 ≤ h.address + h.size

theorem written (range : c.places.startup = some (first,stop))
    (opened : File.open b c.places.startup = .ok c.file) (rows : Rows b first stop) :
    (c.fillable && c.bindable && c.counted && c.answerable) = true := by
  rw [range] at opened
  obtain ⟨reads,started⟩ := reader opened
  have facts : ∀ e ∈ c.view.entries, e.code = 37 ∧ e.row = 0 ∧ Writable c e := by
    intro e mem
    change e ∈ c.file.view.entries at mem
    rcases started.entries with ⟨_,empty⟩ | ⟨_,off,mapped,entries⟩
    · simp [empty] at mem
    rw [entries] at mem
    obtain ⟨i,hi,found⟩ := List.mem_filterMap.mp mem
    rw [reads.segments] at mapped
    dsimp only at found
    split at found
    · cases found
    rename_i nonzero
    obtain ⟨info,h,load,write,lo,hi⟩ :=
      rows off mapped i (List.mem_range.mp hi) (fun eq => nonzero (beq_iff_eq.mpr eq))
    cases found
    obtain ⟨header,kind⟩ := Short.mem_loads.mp load
    refine ⟨?_,?_,h.segment,h.flags,h.align,?_,kind,write,lo,hi⟩
    · simp only [info]
    · simp only [info]
    · rw [view,reads.access]
      exact List.mem_map_of_mem header
  exact (resolver_iff opened fun e mem => (facts e mem).1).mpr fun e mem =>
    ⟨(facts e mem).2.2,.inl (facts e mem).2.1⟩

/-- No relocation, header permission, or symbol count premise. -/
theorem empty (range : c.places.startup = some (first,first))
    (opened : File.open b c.places.startup = .ok c.file) :
    (c.fillable && c.bindable && c.counted && c.answerable) = true :=
  written range opened (by simp [Rows])

#print axioms resolver_iff
#print axioms written
#print axioms empty
end SystemLink.Meaning.DriverWrittenWords

import LinkReferenceArchLoad

/-! The frame stream contains exactly the records for selected code.
The CIE reference counts back from the FDE pointer field and the
initial PC is relative to the address of its own field. -/
namespace LinkReference.Arch.Frame
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Mapping

theorem inventory (off : Nat) (rs : List Record) : (positions off rs).map Prod.snd = rs := by
  induction rs generalizing off with
  | nil => rfl
  | cons _ _ ih => simp [positions,ih]

theorem selected (j : Job) (rs : List Record) (r : Record) :
    (∃ off, (off,r) ∈ positions 20 (rs.filter (live j))) ↔
      r ∈ rs ∧ ∃ p ∈ j.parts, p.block.id = r.code := by
  have records := inventory 20 (rs.filter (live j))
  have same := List.mem_map (f := Prod.snd) (b := r) (l := positions 20 (rs.filter (live j)))
  rw [records] at same
  simpa [live,Prod.exists] using same.symm

theorem extent {start off : Nat} {rs : List Record} {r : Record}
    (mem : (off,r) ∈ positions start rs) :
    start ≤ off ∧ off+r.size ≤ start+(rs.map Record.size).sum := by
  induction rs generalizing start with
  | nil => cases mem
  | cons s ss ih =>
    simp only [positions,List.mem_cons] at mem
    simp only [List.map_cons,List.sum_cons]
    rcases mem with h|h
    · cases h
      omega
    · obtain ⟨lo,hi⟩ := ih h
      omega

theorem header_sites {machine id obj rs off r} (mem : (off,r) ∈ positions 20 rs) :
    let planned := (part machine id obj rs).block.sites
    word id off (r.size-4) ∈ planned ∧ word id (off+4) (off+4) ∈ planned ∧
    pcField id off r ∈ planned := by
  have hit (s : Site) (h : s ∈ fields id off r) :
      s ∈ (part machine id obj rs).block.sites :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(off,r),mem,h⟩))
  exact ⟨hit _ (by simp [fields]),hit _ (by simp [fields]),hit _ (by simp [fields])⟩

theorem initial_pc {arch j l b id off r} (ok : Audit.Accepts arch j l b)
    (mem : pcField id off r ∈ sites j.source (oracle j.source.input)) :
    let base := atId l id
    let pc := base.address + (off+8)
    let file := base.file + (off+8)
    mapRange (segments b) b.size pc 4 = some file ∧
    (Form.signed.extend (number b file 4) + (↑pc : Int)) % modulus =
      r.pc.destination j l % modulus := by
  have reach := (Arch.loaded ok).fields _ mem
  have valid := ok.2.2.2.2
  have bits := LinkLayout.loaded_ok valid.valid (valid.field mem)
  refine ⟨reach.1,?_⟩
  rw [Fixup.destination,Fixup.winner,lookup_oracle]
  exact bits

/-- Read both structural words and the relocated PC from a successful
build. The payload can include separately relocated RISC-V differences. -/
theorem record_read {arch j b id off r} (ok : (image arch j).encode = some b)
    (scope : Supported j) (aligned : number b 24 8 % arch.ialign = 0)
    (fits : off+r.size < 2^32)
    (live : ∀ s ∈ fields id off r, s ∈ sites j.source (oracle j.source.input)) :
    let base := atId (layout j) id
    number b (base.file+off) 4 + 4 = r.size ∧
    number b (base.file+(off+4)) 4 = off+4 ∧
    (Form.signed.extend (number b (base.file+(off+8)) 4) + (↑(base.address+(off+8)) : Int))
      % modulus = r.pc.destination j % modulus := by
  have cert : Executable j b arch.machine arch.flags := Runtime.Image.correct ok
  have pass : Audit.Accepts arch j (layout j) b :=
    ⟨scope,(implements cert scope).1,(machine_read ok).2,aligned,cert.2⟩
  have pos : 12 ≤ r.size := Nat.le_add_right ..
  refine ⟨?_,?_,(initial_pc pass (live (pcField id off r) (by simp [fields]))).2⟩
  · rw [word_read ok (live (word id off (r.size-4)) (by simp [fields])) (by omega)]
    omega
  · exact word_read ok (live _ (by simp [fields])) (by omega)

end LinkReference.Arch.Frame

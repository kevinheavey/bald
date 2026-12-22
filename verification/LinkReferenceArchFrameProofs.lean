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

theorem sequential_inventory (pos : Nat) (seen : List (Format × Nat)) (rs : List Record) :
    (sequential pos seen rs).map (fun x => x.2.2) = rs := by
  induction rs generalizing pos seen with
  | nil => rfl
  | cons _ _ ih => simp [sequential,ih]

theorem entry_iff {rs start off r} :
    (start,off,r) ∈ entries rs ↔ start = groupStart rs r.format ∧
      (off,r) ∈ positions (start+20) (members rs r.format) := by
  constructor
  · intro mem
    obtain ⟨f,_,row⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp row
    cases eq
    have included := List.mem_map_of_mem (f := Prod.snd) hit
    rw [inventory] at included
    have fmt : r.format = f := beq_iff_eq.mp (List.mem_filter.mp included).2
    rw [fmt]
    exact ⟨rfl,hit⟩
  · rintro ⟨rfl,hit⟩
    have included := List.mem_map_of_mem (f := Prod.snd) hit
    rw [inventory] at included
    have mem := (List.mem_filter.mp included).1
    exact List.mem_flatMap.mpr ⟨r.format,List.mem_eraseDups.mpr (List.mem_map_of_mem mem),
      List.mem_map.mpr ⟨_,hit,rfl⟩⟩

theorem selected (j : Job) (rs : List Record) (r : Record) :
    (∃ start off, (start,off,r) ∈ entries (rs.filter (live j))) ↔
      r ∈ rs ∧ ∃ p ∈ j.parts, p.block.id = r.code := by
  let kept := rs.filter (live j)
  let start := groupStart kept r.format
  have same := List.mem_map (f := Prod.snd) (b := r)
    (l := positions (start+20) (members kept r.format))
  rw [inventory] at same
  simp only [entry_iff,exists_and_left,exists_eq_left]
  simpa [members,kept,start,live,Prod.exists] using same.symm

private theorem kept_all {gc opt mode i ps abs placed}
    (ok : selectParts gc opt mode i ps abs = .ok placed)
    (count : placed.parts.length = ps.length) : placed.parts = ps := by
  dsimp only [selectParts,LinkResolve.winners] at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,extra⟩ := bind_read more
  obtain ⟨_,_,done⟩ := bind_read extra
  cases done
  exact List.Sublist.eq_of_length (List.filter_sublist.trans List.filter_sublist) count

/-- The second selection sees only the code and data already chosen.
It preserves the entire input sequence, followed by exactly one compact
frame contribution if any record survived. -/
theorem reserved {machine j rs rows placed moved kept}
    (ok : reserve machine j rs rows = .ok (placed,moved,kept)) :
    kept = rs.filter (live j) ∧
      ((kept = [] ∧ placed = j) ∨ ∃ first rest, kept = first :: rest ∧
        ∃ p ∈ j.parts, p.block.id = first.code ∧
          placed.parts = j.parts ++ [part machine first.pc.owner p.block.object kept]) := by
  unfold reserve at ok
  dsimp only at ok
  cases eq : rs.filter (live j) with
  | nil =>
    rw [eq] at ok
    cases ok
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | cons first rest =>
    rw [eq] at ok
    dsimp only at ok
    cases found : j.parts.find? (·.block.id == first.code) with
    | none => rw [found] at ok; cases ok
    | some p =>
      rw [found] at ok
      obtain ⟨_,_,next⟩ := bind_read ok
      obtain ⟨out,sel,more⟩ := bind_read next
      obtain ⟨_,len,more⟩ := bind_read more
      obtain ⟨_,_,done⟩ := bind_read more
      cases done
      have code := List.find?_some found
      exact ⟨rfl,.inr ⟨first,rest,rfl,p,List.mem_of_find?_eq_some found,
        beq_iff_eq.mp code,kept_all sel (by simpa using beq_iff_eq.mp (checked len))⟩⟩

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

private theorem bound (size : Format → Nat) {fs : List Format} {f : Format} (h : f ∈ fs) :
    ((fs.takeWhile (· != f)).map size).sum + size f ≤ (fs.map size).sum := by
  induction fs with
  | nil => cases h
  | cons x xs ih =>
    by_cases eq : x = f
    · simp [eq]
    have smaller := ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
    simp [eq,bne_iff_ne]
    omega

theorem contained {rs start off r} (h : (start,off,r) ∈ entries rs) :
    start = groupStart rs r.format ∧ start+20 ≤ off ∧ off+r.size ≤ endOffset rs := by
  obtain ⟨same,row⟩ := entry_iff.mp h
  obtain ⟨lo,hi⟩ := extent row
  have included := List.mem_map_of_mem (f := Prod.snd) row
  rw [inventory] at included
  have mem : r.format ∈ formats rs :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem (List.mem_filter.mp included).1)
  have fit : groupStart rs r.format + groupSize rs r.format ≤ endOffset rs := bound _ mem
  unfold groupSize at fit
  exact ⟨same,lo,by omega⟩

/-- Both record orders supply every byte of the associated CIE. -/
theorem cie_sites {machine id obj stop rows start off r i x}
    (mem : (start,off,r) ∈ rows) (field : (i,x) ∈ (cie machine r.format).indexed) :
    Site.mk id (start+i) .literal none x false ∈
      (render machine id obj stop rows).block.sites := by
  have h : (start,r.format) ∈ headers rows :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩)
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,field,rfl⟩⟩))

theorem header_sites {machine id obj rs start off r} (mem : (start,off,r) ∈ entries rs) :
    let planned := (part machine id obj rs).block.sites
    word id off (r.size-4) ∈ planned ∧ word id (off+4) (off+4-start) ∈ planned ∧
    pcField id off r ∈ planned := by
  have hit (s : Site) (h : s ∈ fields id start off r) :
      s ∈ (part machine id obj rs).block.sites :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(start,off,r),mem,h⟩))
  exact ⟨hit _ (by simp [fields]),hit _ (by simp [fields]),hit _ (by simp [fields])⟩

theorem initial_pc {arch j l b id off r} (ok : Audit.Accepts arch j l b)
    (mem : pcField id off r ∈ sites j.source (oracle j.source.input)) :
    let base := atId l id
    let pc := base.address + (off+8)
    let file := base.file + (off+8)
    mapRange (segments b) b.size pc 4 = some file ∧
    (Form.signed.extend (number b file 4) + (↑pc : Int)) % modulus =
      r.pc.destination j l % modulus := by
  exact pc32_read (r := {r.pc with owner := id, offset := off+8}) ok mem

/-- Read both structural words and the relocated PC from a successful
build. The payload can include separately relocated RISC-V differences. -/
theorem record_read {arch j b id rs start off r} (ok : (image arch j).encode = some b)
    (scope : Supported j) (aligned : number b 24 8 % arch.ialign = 0)
    (mem : (start,off,r) ∈ entries rs) (fits : endOffset rs < 2^32)
    (live : ∀ s ∈ fields id start off r, s ∈ sites j.source (oracle j.source.input)) :
    let base := atId (layout j) id
    number b (base.file+off) 4 + 4 = r.size ∧
    start + number b (base.file+(off+4)) 4 = off+4 ∧
    (Form.signed.extend (number b (base.file+(off+8)) 4) + (↑(base.address+(off+8)) : Int))
      % modulus = r.pc.destination j % modulus := by
  have cert : Executable j b arch.machine arch.flags := Runtime.Image.correct ok
  have pass : Audit.Accepts arch j (layout j) b :=
    ⟨scope,(implements cert scope).1,(machine_read ok).2,aligned,cert.2⟩
  obtain ⟨_,lo,hi⟩ := contained mem
  have pos : 12 ≤ r.size := Nat.le_add_right ..
  refine ⟨?_,?_,(initial_pc pass (live (pcField id off r) (by simp [fields]))).2⟩
  · rw [word_read ok (live (word id off (r.size-4)) (by simp [fields])) (by omega)]
    omega
  · rw [word_read ok (live (word id (off+4) (off+4-start)) (by simp [fields])) (by omega)]
    omega

end LinkReference.Arch.Frame

import ShortImageProofs
import SystemLinkMeaning

/-! Static ELF64, with an empty startup relocation range. The witness is a
program header decoded from the finished file. Nothing is assumed about
output buffer initialization or stores in gaps between file sections. -/
namespace DriverBssMemory
open SystemLink SystemLink.Meaning Relr

variable {b : ByteArray} {f : File} {start a n : Nat} {h : Short.Header}

private theorem reader (opened : File.open b (some (start,start)) = .ok f) :
    f.bytes = b ∧ Short.Reads b f.view ∧ f.view.entries = [] ∧ f.view.tags = [] := by
  unfold File.open at opened
  split at opened
  · rename_i v read
    cases opened
    obtain ⟨reads,started⟩ := Short.view_reads read
    exact ⟨rfl,reads,(started.entries.resolve_right (fun bad => bad.1 rfl)).2,started.tags⟩
  · cases opened

/-- The half-open interval may start at p_filesz and end at p_memsz. -/
structure Tail (b : ByteArray) (h : Short.Header) (a n : Nat) : Prop where
  load : h ∈ Short.loads b
  rw : h.flags &&& 6 = 6
  lo : h.address + h.stored ≤ a
  hi : a + n ≤ h.address + h.size

/-- The loader has no file offset for any byte here, even if the file
continues beyond the stored part of this load. -/
theorem content (opened : File.open b (some (start,start)) = .ok f) (t : Tail b h a n) :
    f.view.allows 6 a n = true ∧ f.view.zeros f.bytes a n = true ∧ f.still a n = true ∧
    ∀ i < n, Mapping.offsetOf f.view.segments (a+i) = none ∧
      Mapping.loadedByte f.view.segments (Elf.bytes b) (a+i) = some 0 := by
  obtain ⟨_,reads,entries,tags⟩ := reader opened
  obtain ⟨mem,kind⟩ := Short.mem_loads.mp t.load
  have lo := t.lo
  have hi := t.hi
  refine ⟨?_,?_,?_,?_⟩
  · unfold View.allows
    rw [reads.access,List.any_map,List.any_eq_true]
    exact ⟨h,mem,by simp [Short.Header.segment,kind,t.rw,hi,show h.address ≤ a by omega]⟩
  · apply Bool.or_eq_true_iff.mpr
    left
    rw [reads.access,List.any_map,List.any_eq_true]
    exact ⟨h,mem,by simp [Short.Header.segment,kind,lo,hi]⟩
  · simp [File.still,View.writes,View.eager,entries,tags]
  · intro i lt
    have sm : h.segment ∈ f.view.segments := by
      rw [reads.segments]
      exact List.mem_map_of_mem mem
    exact Mapping.bss f.read.layout sm kind (by simp only [Short.Header.segment]; omega)
      (by simp only [Short.Header.segment]; omega) _

/-- With the kernel's page layout premises, these are also the bytes
after startup in the short program semantics. -/
theorem fixed (opened : File.open b (some (start,start)) = .ok f) (t : Tail b h a n)
    (loads : Short.Loads false b) {i : Nat} (lt : i < n) :
    (Short.Image.fixed b (Short.choicesOf f.view)).memory (a+i) = some (.byte 0) := by
  obtain ⟨bytes,reads,entries,_⟩ := reader opened
  have zeros := (content opened t).2.1
  rw [bytes] at zeros
  have still : Short.Still f.view a n := by simp [Short.Still,entries]
  rw [Short.fixed_still still lt,Short.zeros_mapped reads loads zeros lt]
  rfl

variable {c : Case} {i : Nat}

/-- An actual placement in the selected program, indexed as in Means.
Exclude TLS, whose zero storage belongs to each thread separately. -/
structure Kept (c : Case) (i a : Nat) : Prop where
  present : (i,a) ∈ c.present
  name : (c.data i).name = ".bss"
  kind : (c.data i).kind = 8
  alloc : (c.data i).alloc = true
  writes : (c.data i).writes = true
  code : (c.data i).code = false
  tls : (c.data i).tls = false
  aligned : a % (c.data i).align = 0

theorem holds (opened : File.open b (some (start,start)) = .ok c.file)
    (k : Kept c i a) (t : Tail b h a (c.data i).size) : c.holds i a = true := by
  obtain ⟨access,zeros,still,_⟩ := content opened t
  have zero : (c.data i).zero = true := by simp [Contribution.zero,k.kind]
  simp [Case.holds,Case.noted,k.kind,k.aligned,k.tls,k.code,k.writes,zero,
    Case.view,Case.bytes,access,zeros,still]

/-- Discharge this contribution in the sections condition of Means.
The other placed sections retain their original obligations. -/
theorem sections (opened : File.open b (some (start,start)) = .ok c.file)
    (k : Kept c i a) (t : Tail b h a (c.data i).size)
    (rest : ∀ p ∈ c.present, p ≠ (i,a) → Case.whole (c.data p.1) = true → c.holds p.1 p.2 = true) :
    c.sections = true := by
  apply List.all_eq_true.mpr
  rintro ⟨j,x⟩ mem
  by_cases eq : (j,x) = (i,a)
  · cases eq
    simp [holds opened k t]
  · cases whole : Case.whole (c.data j) with
    | false => simp [whole]
    | true => simp [rest (j,x) mem eq whole]

/-- A span straddling the split is neither wholly in a zero tail nor
wholly stored. Even a stored prefix of zeros cannot satisfy View.zeros.
Use layout separation so a second header cannot supply either witness. -/
theorem straddles (opened : File.open b (some (start,start)) = .ok f)
    (load : h ∈ Short.loads b) (lo : h.address ≤ a) (stored : a < h.address+h.stored)
    (cross : h.address+h.stored < a+n) (hi : a+n ≤ h.address+h.size) :
    f.view.zeros f.bytes a n = false := by
  obtain ⟨_,reads,_,_⟩ := reader opened
  obtain ⟨mem,kind⟩ := Short.mem_loads.mp load
  have sm : h.segment ∈ f.view.segments := by
    rw [reads.segments]
    exact List.mem_map_of_mem mem
  have layout := f.read.layout
  have first : Mapping.mapRange f.view.segments f.bytes.size a 1 =
      some (Mapping.translate h.segment a) :=
    (Mapping.certified_iff layout).mpr ⟨h.segment,sm,kind,lo,stored,stored,rfl⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  unfold View.zeros at ok
  rcases Bool.or_eq_true_iff.mp ok with tail | file
  · rw [reads.access,List.any_map,List.any_eq_true] at tail
    obtain ⟨g,gm,inside⟩ := tail
    simp only [Function.comp_apply,Short.Header.segment,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at inside
    have sg : g.segment ∈ f.view.segments := by
      rw [reads.segments]
      exact List.mem_map_of_mem gm
    have absent := (Mapping.bss layout sg inside.1.1 inside.1.2
      (by simp only [Short.Header.segment]; omega) (Elf.bytes b)).1
    rw [(Mapping.mapRange_sound first).1] at absent
    contradiction
  · cases off : f.view.offset f.bytes a n with
    | none =>
      rw [off] at file
      simp only [beq_iff_eq] at file
      omega
    | some p =>
      let j := h.address+h.stored-a
      have mapped := (Mapping.loaded_range layout off (Elf.bytes b) j (by unfold j; omega)).1
      have absent := (Mapping.bss layout sm kind (p := a+j)
        (by simp only [Short.Header.segment,j]; omega)
        (by simp only [Short.Header.segment,j]; omega) (Elf.bytes b)).1
      rw [mapped] at absent
      contradiction

/-- A kept whole section makes the failure observable in Means. -/
theorem overlap (opened : File.open b (some (start,start)) = .ok c.file)
    (k : Kept c i a) (plain : Case.mergeable (c.data i) = false)
    (load : h ∈ Short.loads b) (lo : h.address ≤ a) (stored : a < h.address+h.stored)
    (cross : h.address+h.stored < a+(c.data i).size)
    (hi : a+(c.data i).size ≤ h.address+h.size) : c.sections = false := by
  have bad := straddles opened load lo stored cross hi
  have nonempty : (c.data i).size ≠ 0 := by omega
  have zero : (c.data i).zero = true := by simp [Contribution.zero,k.kind]
  have fails : c.holds i a = false := by
    simp [Case.holds,nonempty,zero,k.tls,Case.view,Case.bytes,bad]
  apply Bool.eq_false_iff.mpr
  intro all
  have here := List.all_eq_true.mp (show c.present.all
    (fun (j,x) => !Case.whole (c.data j) || c.holds j x) = true from all) _ k.present
  simp [Case.whole,plain,Frames.named,k.name,fails] at here

/-- Even a valid zero tail is insufficient if a startup write touches it. -/
theorem written (k : Kept c i a) {site width x : Nat}
    (write : (site,width) ∈ c.file.view.writes c.file.bytes)
    (inside : a ≤ x ∧ x < a+(c.data i).size) (touch : site ≤ x ∧ x < site+width) :
    c.holds i a = false := by
  have still : c.file.still a (c.data i).size = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    unfold File.still at ok
    have apart := List.all_eq_true.mp ok _ write
    simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
    omega
  have nonempty : (c.data i).size ≠ 0 := by omega
  have zero : (c.data i).zero = true := by simp [Contribution.zero,k.kind]
  simp [Case.holds,nonempty,zero,k.tls,still]

#print axioms content
#print axioms fixed
#print axioms holds
#print axioms sections
#print axioms straddles
#print axioms overlap
#print axioms written
end DriverBssMemory

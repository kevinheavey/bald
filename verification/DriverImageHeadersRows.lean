import DriverReadPages
import DriverNoChangeBytes

/-! ELF64 rows from a native placement, before encoding. The GNU
no-interpreter pass has just one non-LOAD. A writer with PT_PHDR can
instead supply its table_row witness. No fixed base or code address. -/
namespace LinkReference.Equivalence.DriverImageHeaders
open SystemLink SystemLink.Meaning DriverReadPages Relr.Elf

variable {native rows : List Segment} {b : ByteArray} {c : Case}

def TableRow (native : List Segment) (n : Nat) (r : Segment) : Prop :=
  r.kind = 6 ∧ r.offset = 64 ∧ r.filesz = 56*n ∧ r.memsz = 56*n ∧
    ∃ s ∈ native, s.offset ≤ 64 ∧ 64 + 56*n ≤ s.offset + s.filesz ∧
      r.addr = s.addr + (64-s.offset)

/-- Native LOADs use their stated file offsets (including any adjustment
for an empty LOAD). The front reservation is measured in file bytes. -/
structure Placement (native rows : List Segment) : Prop where
  small : rows.length < 65536
  fit : ∀ s ∈ rows, Fits s
  loaded : rows.filter (·.kind == 1) = native
  permissions : ∀ s ∈ native, s.flags = 4 ∨ s.flags = 5 ∨ s.flags = 6
  front : ∃ s ∈ native, s.offset = 0 ∧ 64 + 56*rows.length ≤ s.filesz
  extra : ∃ stack, stack.kind = 0x6474e551 ∧ stack.flags = 6 ∧
    (rows.filter (·.kind != 1) = [stack] ∨
      ∃ r, rows.filter (·.kind != 1) = [r,stack] ∧ TableRow native rows.length r)

theorem Placement.gnu (fit : ∀ s ∈ rows, Fits s)
    (loaded : rows.filter (·.kind == 1) = native)
    (permissions : native.map (·.flags) = [4,5,6])
    (count : rows.length = 4)
    (front : ∃ s ∈ native, s.offset = 0 ∧ 288 ≤ s.filesz)
    (stack : ∃ s ∈ rows, s.kind = 0x6474e551 ∧ s.flags = 6) :
    Placement native rows := by
  refine ⟨by omega,fit,loaded,?_,by rw [count]; exact front,?_⟩
  · intro s m
    have h := List.mem_map_of_mem (f := Segment.flags) m
    simpa [permissions] using h
  · have split (rs : List Segment) :
        (rs.filter (·.kind == 1)).length + (rs.filter (·.kind != 1)).length = rs.length := by
      induction rs with
      | nil => rfl
      | cons r rs ih => by_cases k : r.kind = 1 <;> simp [k] <;> omega
    have len := split rows
    rw [loaded,count] at len
    have three : native.length = 3 := by simpa using congrArg List.length permissions
    obtain ⟨r,only⟩ := List.length_eq_one_iff.mp
      (show (rows.filter (·.kind != 1)).length = 1 by omega)
    obtain ⟨s,m,k,f⟩ := stack
    have hit : s ∈ rows.filter (·.kind != 1) := List.mem_filter.mpr ⟨m,by simp [k]⟩
    rw [only,List.mem_singleton] at hit
    exact ⟨s,k,f,.inl (by rw [hit,only])⟩

private theorem member (h : Placement native rows) {s} (m : s ∈ native) :
    s ∈ rows ∧ s.kind = 1 := by
  rw [← h.loaded] at m
  exact ⟨(List.mem_filter.mp m).1,eq_of_beq (List.mem_filter.mp m).2⟩

/-- The reader's range lookup agrees with the writer's choice of LOAD
even when PT_PHDR comes before that LOAD in the table. -/
theorem mapped (h : Placement native rows) (read : Readback c.view rows)
    {r} (table : TableRow native rows.length r) :
    c.near r.addr r.filesz = some r.offset := by
  obtain ⟨_,off,sz,_,s,m,lo,hi,addr⟩ := table
  obtain ⟨mem,kind⟩ := member h m
  have pos := List.length_pos_of_mem mem
  have seen : seg (program s) ∈ c.view.segments := by
    rw [read.segments]
    exact List.mem_map.mpr ⟨s,mem,rfl⟩
  apply (Relr.Mapping.certified_iff c.file.read.layout).mpr
  refine ⟨_,seen,kind,?_,?_,?_,?_⟩
  all_goals simp only [seg,program,Relr.Mapping.translate] <;> omega

set_option maxHeartbeats 1200000 in
theorem headers (h : Placement native rows) (bytes : Serialized b rows)
    (fixed : number b 16 2 = 2) (nx : c.options.execStack = false) {point : Nat}
    (ok : File.open b (some (point,point)) = .ok c.file) : c.headers = true := by
  have read : Readback c.view rows := DriverReadPages.readback bytes h.small h.fit ok
  have same : c.bytes = b := (DriverNoChangeBytes.reader ok).1
  have kind : c.view.kind = 2 := (DriverLoadAlign.opened ok).2.trans fixed
  obtain ⟨a,d,e,rest,first,middle,_,written⟩ := bytes
  obtain ⟨start,_,count⟩ := DriverNoUnwindHeader.locator (b := b) a d
    (e ++ rows.flatMap encoded ++ rest) first middle
    (by simpa only [List.append_assoc] using written) h.small
  obtain ⟨stack,sk,sf,extra⟩ := h.extra
  have present : stack ∈ rows.filter (·.kind != 1) := by
    rcases extra with eq|⟨r,eq,_⟩ <;> simp [eq]
  unfold Case.headers
  rw [same,read.segments,read.access,start,count,kind]
  simp only [Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨⟨.inr ?_,.inr ?_⟩,.inl (.inl (.inr rfl))⟩,List.all_eq_true.mpr ?_⟩
  · obtain ⟨s,m,off,room⟩ := h.front
    obtain ⟨mem,k⟩ := member h m
    exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨s,mem,rfl⟩,by simp [seg,program,k,off,room]⟩
  · exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨stack,(List.mem_filter.mp present).1,rfl⟩,
      by simp [seg,program,sk]⟩
  · intro x mx
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp mx
    by_cases k : s.kind = 1
    · have mem : s ∈ native := by rw [← h.loaded]; exact List.mem_filter.mpr ⟨m,by simp [k]⟩
      rcases h.permissions _ mem with f|f|f <;> simp [seg,program,k,f]
    have other : s ∈ rows.filter (·.kind != 1) := List.mem_filter.mpr ⟨m,by simp [k]⟩
    have which : s = stack ∨ TableRow native rows.length s := by
      rcases extra with eq|⟨r,eq,table⟩
      · exact .inl (by simpa [eq] using other)
      · rw [eq,List.mem_cons,List.mem_singleton] at other
        exact other.elim (fun same => .inr (same.symm ▸ table)) Or.inl
    rcases which with rfl|table
    · simp [seg,program,sk,sf,nx]
    · have near := mapped h read table
      obtain ⟨tag,off,sz,mem,_⟩ := table
      rw [off,sz] at near
      simp [seg,program,tag,near,off,sz,mem]

#print axioms Placement.gnu
#print axioms mapped
#print axioms headers
end LinkReference.Equivalence.DriverImageHeaders

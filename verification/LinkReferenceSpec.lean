import LinkReferenceFillAudit
import LinkReferenceAgreement
import LinkReferencePhysical

/-! The loader-facing contract has no canonical literals for file offsets,
load addresses or section order. A validated producer and the reference
constructor can therefore meet the same contract at different layouts. -/
namespace LinkReference
open LinkLayout LinkPlan LinkObjects Relr.Mapping Relr.Elf

/-- Even a partial last file page is harmless when the first live
reservation starts on a later, anonymous page. -/
def Program.ZeroAt (h : Program) (a size : Nat) :=
  size = 0 ∨ h.flags = 6 ∨ h.segment.filesz = 0 ∨ up (h.segment.vaddr + h.segment.filesz) ≤ a

instance (h : Program) (a size : Nat) : Decidable (h.ZeroAt a size) := by
  unfold Program.ZeroAt
  infer_instance

theorem Program.SafeTail.zeroAt {h : Program} (safe : h.SafeTail) {a size : Nat}
    (lo : h.segment.vaddr + h.segment.filesz ≤ a) (hi : a + size ≤ h.segment.vaddr + h.segment.memsz) :
    h.ZeroAt a size := by
  unfold Program.SafeTail page at safe
  unfold Program.ZeroAt up
  omega

/-- What a load can serve as. If read-only data can lie in the load of the code, that load also serves as one without execute permission. -/
def Program.roles (shared : Bool) (h : Program) : List Program :=
  if shared && h.flags == 5 then [h,{h with flags := 4}] else [h]

/-- The loads of a file with all their roles. -/
def roles (shared : Bool) (ps : List Program) : List Program := ps.flatMap (Program.roles shared)

@[simp] theorem roles_off (ps : List Program) : roles false ps = ps := by
  induction ps with
  | nil => rfl
  | cons h ps ih => simpa [roles,Program.roles] using ih

theorem mem_roles {shared : Bool} {ps : List Program} {h : Program} (mem : h ∈ ps) : h ∈ roles shared ps := by
  refine List.mem_flatMap.mpr ⟨h,mem,?_⟩
  unfold Program.roles
  split <;> simp

theorem roles_mono {shared : Bool} {ps qs : List Program} (sub : ∀ h ∈ ps, h ∈ qs) : ∀ h ∈ roles shared ps, h ∈ roles shared qs := by
  intro h mem
  obtain ⟨k,mk,at_⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨k,sub k mk,at_⟩

/-- A role is the load itself, or the load of the code as one of read-only data, and only if an option asks for it. -/
theorem of_roles {shared : Bool} {ps : List Program} {h : Program} (mem : h ∈ roles shared ps) :
    ∃ k ∈ ps, k.segment = h.segment ∧ (k = h ∨ shared = true ∧ k.flags = 5 ∧ h.flags = 4) := by
  obtain ⟨k,mk,at_⟩ := List.mem_flatMap.mp mem
  unfold Program.roles at at_
  split at at_
  · rename_i on
    simp only [Bool.and_eq_true,beq_iff_eq] at on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at at_
    rcases at_ with rfl | rfl
    · exact ⟨h,mk,rfl,.inl rfl⟩
    · exact ⟨k,mk,rfl,.inr ⟨on.1,on.2,rfl⟩⟩
  · obtain rfl := List.mem_singleton.mp at_
    exact ⟨h,mk,rfl,.inl rfl⟩

/-- Only read-only data can lie in a load that also has other data. -/
theorem same_role {shared : Bool} {ps : List Program} {h : Program} (mem : h ∈ roles shared ps) (other : h.flags ≠ 4) : h ∈ ps := by
  obtain ⟨k,mk,_,rfl | ⟨_,_,read⟩⟩ := of_roles mem
  · exact mk
  · exact absurd read other

theorem segment_roles {shared : Bool} {b : ByteArray} {h : Program} (mem : h ∈ roles shared (loads b)) : h.segment ∈ segments b := by
  obtain ⟨k,mk,same,_⟩ := of_roles mem
  exact same ▸ List.mem_map_of_mem mk

/-- The two coordinates must describe the very same bytes of a load. -/
def Houses (p : Part) (base : Base) (h : Program) : Prop :=
  let seg := h.segment
  seg.kind = 1 ∧ h.flags = partPermissions p ∧
  seg.vaddr ≤ base.address ∧
  (if p.zeroFill then
    seg.vaddr + seg.filesz ≤ base.address ∧ base.address + p.size ≤ seg.vaddr + seg.memsz ∧
    h.ZeroAt base.address p.size
   else
    base.address + p.size ≤ seg.vaddr + seg.filesz ∧
    base.file = coordinate p (seg.offset + (base.address - seg.vaddr))) ∧
  base.address % (max 1 p.alignment) = 0

instance (p : Part) (base : Base) (h : Program) : Decidable (Houses p base h) := by
  unfold Houses
  infer_instance

/-- GNU ld can omit a PT_LOAD whose only inputs are empty. Such
symbols still have bounded, aligned addresses. Every nonempty input,
including a single byte of BSS, needs its full load witness. -/
def Placement (ps : List Program) (p : Part) (base : Base) : Prop :=
  if p.size = 0 then
    base.file = 0 ∧ base.address < 2^47 ∧ base.address % max 1 p.alignment = 0
  else ∃ h ∈ ps, Houses p base h

instance (ps : List Program) (p : Part) (base : Base) : Decidable (Placement ps p base) := by
  unfold Placement
  infer_instance

theorem Placement.roles {ps p base} (ok : Placement ps p base) (shared : Bool) : Placement (roles shared ps) p base := by
  unfold Placement at ok ⊢
  split
  · rwa [ite_eq_left ‹_›] at ok
  · rw [ite_eq_right ‹_›] at ok
    exact ok.imp fun _ h => ⟨mem_roles h.1,h.2⟩

theorem Placement.load {ps p base} (ok : Placement ps p base) (pos : 0 < p.size) :
    ∃ h ∈ ps, Houses p base h := by
  simpa only [Placement,ite_eq_right (Nat.ne_of_gt pos)] using ok

theorem Placement.aligned {ps p base} (ok : Placement ps p base) :
    base.address % max 1 p.alignment = 0 := by
  unfold Placement at ok
  split at ok
  · exact ok.2.2
  obtain ⟨_,_,_,_,_,_,align⟩ := ok
  exact align

def BssInput (l : Layout) (h : Program) (p : Part) : Prop :=
  p.zeroFill = true ∧ 0 < p.size ∧ Houses p (atId l p.block.id) h

instance (l h p) : Decidable (BssInput l h p) := by unfold BssInput; infer_instance

/-- An output ALIGN can exceed every input alignment. Replay with the
observed table size and require the whole output, including padding,
and a nonempty input in this very load. -/
def ScriptBss (j : Job) (l : Layout) (n : Nat) (h : Program) : Prop :=
  ∃ src ∈ j.options.script, ∃ plan ∈ Packing.ScriptLayout.replay src j n,
    ∃ g ∈ plan.groups, g.zero = true ∧ 2^g.exponent = h.align ∧ g.align = h.align ∧
      (∃ a ∈ g.requested, a % h.align = 0 ∧ h.segment.vaddr ≤ a ∧
        Packing.finish a g.parts g.padding ≤ h.segment.vaddr + h.segment.memsz) ∧
      ∃ p ∈ g.parts, BssInput l h p

instance (j l n h) : Decidable (ScriptBss j l n h) := by unfold ScriptBss; infer_instance

/-- After stripping, the least file offset congruent to the VMA can
exceed the image size. Require a live NOBITS input in this load and
justify its above-page alignment from the input or its output rule. -/
def WideBss (j : Job) (l : Layout) (n : Nat) (h : Program) : Prop :=
  page < h.align ∧ h.segment.offset < h.align ∧ 0 < h.segment.memsz ∧
    ((∃ p ∈ j.parts, p.alignment = h.align ∧ BssInput l h p) ∨ ScriptBss j l n h)

instance (j l n h) : Decidable (WideBss j l n h) := by unfold WideBss; infer_instance

theorem WideBss.owner {j l n h} (ok : WideBss j l n h) :
    ∃ p ∈ j.parts, BssInput l h p := by
  rcases ok.2.2.2 with ⟨p,mem,_,live⟩ | script
  · exact ⟨p,mem,live⟩
  obtain ⟨_,_,plan,_,g,row,_,_,_,_,p,part,live⟩ := script
  exact ⟨p,plan.perm.mem_iff.mp (List.mem_flatMap.mpr ⟨g,row,part⟩),live⟩

/-- A linker can end the file before a load of zeros and keep the offset that it would have had there: the first one that
is congruent to the VMA. Require a live NOBITS input in this load, which must also justify an alignment above a page. -/
def TailBss (size : Nat) (j : Job) (l : Layout) (n : Nat) (h : Program) : Prop :=
  h.segment.offset < size + max page h.align ∧ 0 < h.segment.memsz ∧
    ((∃ p ∈ j.parts, (h.align ≤ page ∨ p.alignment = h.align) ∧ BssInput l h p) ∨ ScriptBss j l n h)

instance (size j l n h) : Decidable (TailBss size j l n h) := by unfold TailBss; infer_instance

/-- A load beyond EOF has no file bytes. A vacuous load must be at
the next file page boundary. A live one must explain its offset with
a reservation in the checked placement. -/
def Static (size : Nat) (h : Program) (j : Job) (l : Layout) (table : Nat) : Prop :=
  let seg := h.segment
  seg.kind ≠ 2 ∧ seg.kind ≠ 3 ∧
  (seg.kind = 0x6474e551 → h.flags = 6) ∧
  (seg.kind = 1 →
    (seg.offset + seg.filesz ≤ size ∨
      (seg.filesz = 0 ∧ ((seg.memsz = 0 ∧ seg.offset = up size) ∨ WideBss j l table h ∨ TailBss size j l table h) ∧
        seg.offset < 2^64)) ∧
    seg.filesz ≤ seg.memsz ∧
    seg.vaddr + seg.memsz < 2^47 ∧ seg.offset % page = seg.vaddr % page ∧
    (h.flags = 4 ∨ h.flags = 5 ∨ h.flags = 6) ∧
    h.align &&& (h.align-1) = 0 ∧
    seg.offset % max 1 h.align = seg.vaddr % max 1 h.align)

instance (n : Nat) (h : Program) (j l table) : Decidable (Static n h j l table) := by
  unfold Static
  infer_instance

/-- Two live segments on one page must agree about permissions and
file translation. Remapping file bytes across a zero-fill tail, or
starting with a pure anonymous mapping, would destroy earlier bytes. -/
def SharedPage (h k : Program) : Prop :=
  h.flags = k.flags ∧ h.segment.vaddr + h.segment.memsz ≤ k.segment.vaddr ∧
  h.segment.filesz = h.segment.memsz ∧ 0 < k.segment.filesz ∧
  h.segment.offset + k.segment.vaddr = k.segment.offset + h.segment.vaddr

instance (h k : Program) : Decidable (SharedPage h k) := by unfold SharedPage; infer_instance

def NextLoad (h k : Program) : Prop :=
  h.segment.kind = 1 → k.segment.kind = 1 →
    (up (h.segment.vaddr + h.segment.memsz) ≤ k.segment.vaddr ∨ SharedPage h k) ∧
      SeparateFiles h.segment k.segment

instance (h k : Program) : Decidable (NextLoad h k) := by
  unfold NextLoad
  infer_instance

/-- GNU-style SIZEOF_HEADERS can put the read-only ELF headers and
the start of aligned text on one page. Both mmaps must translate
that page to the same file page. The prefix must contain exactly
the complete headers. Alignment padding can precede the first instruction. -/
def HeaderPage (b : ByteArray) (h k : Program) : Prop :=
  h.segment.kind = 1 ∧ k.segment.kind = 1 ∧ h.flags = 4 ∧ k.flags = 5 ∧
  number b 32 8 = 64 ∧ h.segment.offset = 0 ∧
  h.segment.filesz = Packing.ScriptLayout.tableSize b ∧
  k.segment.offset < page ∧ h.segment.memsz = h.segment.filesz ∧
  h.segment.filesz ≤ k.segment.offset ∧ k.segment.vaddr = h.segment.vaddr + k.segment.offset ∧
  0 < k.segment.filesz

def Follows (b : ByteArray) (h k : Program) := NextLoad h k ∨ HeaderPage b h k

instance (b : ByteArray) (h k : Program) : Decidable (Follows b h k) := by
  unfold Follows HeaderPage
  infer_instance

theorem Follows.disjoint {b : ByteArray} {h k : Program} (ok : Follows b h k)
    (left : h.segment.kind = 1) (right : k.segment.kind = 1) :
    h.segment.vaddr + h.segment.memsz ≤ k.segment.vaddr ∧
      SeparateFiles h.segment k.segment := by
  rcases ok with before | ⟨_,_,_,_,_,zero,_,_,size,offset,addr,_⟩
  · obtain ⟨sep,disk⟩ := before left right
    exact ⟨sep.elim (Nat.le_trans (up_spec _).1) (·.2.1),disk⟩
  exact ⟨by omega,.inl (.inl (by omega))⟩

def Header (j : Job) (l : Layout) (b : ByteArray) (machine : Nat := 62) : Prop :=
  number b 0 8 % 2^56 = 0x00010102464c457f ∧
  number b 16 2 = 2 ∧ number b 18 2 = machine ∧ number b 20 4 = 1 ∧
  number b 24 8 = target l j.start ∧
  number b 52 2 = 64 ∧ number b 54 2 = 56 ∧
  64 ≤ number b 32 8 ∧ number b 32 8 + 56 * number b 56 2 ≤ b.size ∧
  0 < number b 56 2 ∧ 56 * number b 56 2 ≤ 65536 ∧
  b.size ≤ limit ∧ Packing.PhysicalAt j (loads b) (Packing.ScriptLayout.tableSize b) ∧
  ScriptFill.Matches j (loads b) b

instance (j : Job) (l : Layout) (b : ByteArray) (machine : Nat) : Decidable (Header j l b machine) := by
  unfold Header
  infer_instance

theorem all_placements (ps : List Program) (l : Layout) (parts : List Part) :
    (∀ x ∈ withBases l parts, Placement ps x.1 x.2) ↔
      ∀ p ∈ parts, Placement ps p (atId l p.block.id) := by
  simp [withBases_eq,withBase]

def Mapping (j : Job) (l : Layout) (b : ByteArray) (machine : Nat := 62) : Prop :=
  Header j l b machine ∧ Positioned j l (Packing.ScriptLayout.tableSize b) ∧
  (∀ h ∈ loads b, Static b.size h j l (Packing.ScriptLayout.tableSize b)) ∧ (loads b).Pairwise (Follows b) ∧
  ∀ p ∈ j.parts, Placement (roles j.options.sharedCode (loads b)) p (atId l p.block.id)

instance (j : Job) (l : Layout) (b : ByteArray) (machine : Nat) : Decidable (Mapping j l b machine) := by
  unfold Mapping
  rw [← all_placements]
  infer_instance

/-- Covers both the alternate-layout audit and the writer. -/
theorem Mapping.readonly_zero {j l b machine} (ok : Mapping j l b machine) {p : Part}
    (mem : p ∈ j.parts) (zero : p.zeroFill) (ro : partPermissions p = 4) (live : 0 < p.size) :
    ∃ h ∈ roles j.options.sharedCode (loads b), Houses p (atId l p.block.id) h ∧
      (h.segment.filesz = 0 ∨ up (h.segment.vaddr + h.segment.filesz) ≤ (atId l p.block.id).address) := by
  obtain ⟨h,load,house⟩ := (ok.2.2.2.2 p mem).load live
  refine ⟨h,load,house,?_⟩
  have flags := house.2.1.trans ro
  have span := house.2.2.2.1
  simp only [zero,ite_true,Program.ZeroAt] at span
  omega

theorem Mapping.extent {j l b machine} (ok : Mapping j l b machine) {p : Part}
    (m : p ∈ j.parts) : (atId l p.block.id).address + p.size < 2^47 := by
  have pos := ok.2.2.2.2 p m
  unfold Placement at pos
  split at pos
  · omega
  obtain ⟨h,mem,kind,_,_,span,_⟩ := pos
  obtain ⟨k,mk,same,_⟩ := of_roles mem
  rw [← same] at kind span
  obtain ⟨_,backed,room,_⟩ := (ok.2.2.1 k mk).2.2.2 kind
  split at span <;> omega

def Implements (j : Job) (l : Layout) (b : ByteArray) (machine : Nat := 62) :=
  Mapping j l b machine ∧ ValidAt j.source l b

/-- Given a placement witness, this decision procedure is exact. An
untrusted external witness can be validated just like a recovered one. -/
def verifyAt (j : Job) (l : Layout) (b : ByteArray) : Bool :=
  decide (Mapping j l b) && validateAt j.source l b

theorem verifyAt_iff (j : Job) (l : Layout) (b : ByteArray) :
    verifyAt j l b = true ↔ Implements j l b := by
  simp only [verifyAt,Implements,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff]

private theorem after_header (j : Job) : headerBase j + beginAt j ≤ endAt j := (Packing.monotone ..).1

private theorem fits (j : Job) : fileEnd j ≤ (directory j).size := by
  have room : fileEnd j ≤ (outputTables j).symoff := Nat.le_trans (Nat.le_add_right ..) (outputTables j).space
  simp only [Directory.size,directory,OutputTables.shoff,OutputTables.indexStart,OutputTables.shstr,OutputTables.str]
  omega

private theorem note_programs (j : Job) (size table : Nat) (l : Layout) :
    let aux := propertyPrograms j.propertyBytes (noteStart j) ++ sectionNotes j ++
      attributePrograms j.options.riscvAttributes (fileEnd j)
    aux.Pairwise NextLoad ∧ ∀ h ∈ aux, h.segment.kind ≠ 1 ∧ Static size h j l table := by
  intro aux
  have valid : ∀ h ∈ aux, h.segment.kind ≠ 1 ∧ Static size h j l table := by
    intro h mem
    rcases List.mem_append.mp mem with mem | attr
    case inr =>
      unfold attributePrograms at attr
      split at attr
      · contradiction
      obtain rfl := List.mem_singleton.mp attr
      simp [Static]
    rcases List.mem_append.mp mem with prop | ordinary
    · unfold propertyPrograms at prop
      split at prop
      · contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false] at prop
      rcases prop with rfl | rfl <;> simp [Static]
    · unfold sectionNotes at ordinary
      split at ordinary
      · contradiction
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ordinary
      simp [noteProgram,Static]
  exact ⟨List.pairwise_of_forall_mem_list fun a ha _ _ load => ((valid a ha).1 load).elim,valid⟩

private theorem order (j : Job) : (programs j).Pairwise NextLoad := by
  have props := note_programs j 0 0 []
  rw [programs,List.pairwise_append]
  refine ⟨?_,props.1,fun _ _ h m _ load => (props.2 h m).1 load |>.elim⟩
  rw [List.pairwise_append,List.singleton_append,List.pairwise_cons,List.pairwise_map]
  refine ⟨⟨?_,?_⟩,List.pairwise_singleton ..,?_⟩
  · intro x m
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,disk,_,_⟩ := Packing.bounds mem
    have a : beginAt j % page = 0 := (up_spec _).2.2
    intro _ _
    refine ⟨.inl ?_, .inl (.inl (by simpa using! disk))⟩
    change up (headerBase j + beginAt j) ≤ s.addr
    have base := headerBase_aligned j
    unfold up
    unfold page at a base
    omega
  · refine List.Pairwise.imp ?_ (Packing.separate ..)
    intro a b bounds _ _
    obtain ⟨h,disk,sep⟩ := bounds
    refine ⟨?_,.inl (.inl disk)⟩
    have endA := Nat.add_sub_of_le (Nat.le_trans a.extents.2.1 a.extents.2.2)
    simp only [Packing.Region.program,Packing.Region.load,SharedPage,endA]
    rcases sep with far | share
    · exact .inl far
    exact .inr ⟨share.1,h,congrArg (· - a.addr) share.2.1,
      Nat.sub_pos_of_lt share.2.2.1,share.2.2.2⟩
  · intro _ _ x h
    simp only [List.mem_singleton] at h
    subst x
    simp [NextLoad]

variable {j : Job} {b : ByteArray}

set_option maxHeartbeats 500000 in
theorem implements {machine flags : Nat} (ok : Executable j b machine flags) (scope : Supported j) :
    Implements j (layout j) b machine := by
  have len : fileEnd j ≤ b.size := by rw [ok.1.1]; exact fits j
  have first : beginAt j ≤ b.size := Nat.le_trans (Packing.monotone ..).2 len
  have body : noteStart j ≤ b.size :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (up_spec _).1 first)
  have ident : number b 0 8 = elfIdent (outputTables j).osabi :=
    headRead (c := ⟨0,8,elfIdent (outputTables j).osabi⟩) ok (by simp [elfHeader])
  have start : number b 32 8 = 64 :=
    headRead (c := ⟨32,8,64⟩) ok (by simp [elfHeader])
  have n : number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) ok (by simp [elfHeader])
  refine ⟨?_,ok.2⟩
  unfold Mapping Header
  rw [programTable ok,ident,start,n,program_count]
  refine ⟨⟨elfIdent_magic _,headRead (c := ⟨16,2,2⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨18,2,machine⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨20,4,1⟩) ok (by simp [elfHeader]),entry ok,
    headRead (c := ⟨52,2,64⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨54,2,56⟩) ok (by simp [elfHeader]),Nat.le_refl _,body,by unfold phCount; omega,scope.2.1.1.1,
    by rw [ok.1.1]; exact scope.2.2.2.2.1, Packing.encoded_physical ok scope.2.1.2.2,
    ScriptFill.encoded ok scope.2.1.2.2⟩,
    positioned ok.2.placed (Packing.ScriptLayout.positions ok scope.2.1.2.2),?_,
    (order j).imp (fun h => Or.inl h),?_⟩
  · intro d mem
    have top := scope.1
    have power : page &&& (page - 1) = 0 := by decide
    have firstPage : 0 % page = headerBase j % page := (headerBase_aligned j).symm
    rw [programs,List.mem_append] at mem
    rcases mem with mem | note
    case inr => exact ((note_programs _ _ _ (layout j)).2 d note).2
    rw [List.mem_append,List.singleton_append,List.mem_cons,List.mem_singleton] at mem
    rcases mem with (rfl | m) | rfl
    · refine ⟨by simp,by simp,by simp,fun _ =>
        ⟨.inl ?_,Nat.le_refl _,?_,firstPage,Or.inl rfl,power,firstPage⟩⟩
      · simpa using first
      · change headerBase j + beginAt j < 2^47
        exact Nat.lt_of_le_of_lt (after_header j) top
    · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
      have perms := (scope.2.2.2.1 _ (region_part ms)).1
      obtain ⟨_,_,cap,bound⟩ := Packing.bounds ms
      have same := Packing.congruent s
      refine ⟨by simp [Packing.Region.load],by simp [Packing.Region.load],
        by simp [Packing.Region.load],fun _ =>
          ⟨.inl (Nat.le_trans bound len),Nat.sub_le_sub_right s.extents.2.2 _,?_,same,perms,power,same⟩⟩
      change s.addr + (s.stop-s.addr) < 2^47
      rw [Nat.add_sub_of_le (Nat.le_trans s.extents.2.1 s.extents.2.2)]
      exact Nat.lt_of_le_of_lt cap top
    · simp [Static]
  · intro p h
    obtain ⟨s,mem,rfl⟩ := slot_for h
    obtain ⟨d,addr,perms,lo,span,hit⟩ := image_load ok s mem
    rw [programTable ok] at d
    rw [addr]
    unfold Placement
    split
    · rename_i empty
      refine ⟨by simp [Slot.base,coordinate,empty],?_,hit⟩
      obtain ⟨member,_,_,hi,_⟩ := slot_span mem
      obtain ⟨_,_,cap,_⟩ := Packing.bounds member
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) hi) cap) scope.1
    refine ⟨_,mem_roles d,rfl,perms,lo,?_,hit⟩
    cases z : s.part.zeroFill <;> simp only [z,Bool.false_eq_true,ite_true,ite_false] at span ⊢
    · exact ⟨span.1,congrArg (coordinate s.part) span.2⟩
    · have safe := scope.2.1.1.2 _ (slot_span mem).1
      exact ⟨span.1,span.2.1,safe.zeroAt span.1 span.2.1⟩

theorem linked {r : Request} (ok : link r = .ok b) :
    ∃ job, prepare r = .ok job ∧ Implements job (layout job) b := by
  obtain ⟨job,h,cert⟩ := link_correct ok
  exact ⟨job,h,implements cert (supported h)⟩

theorem executable_entry {l : Layout} {machine : Nat} (ok : Implements j l b machine) (scope : Supported j) :
    ∃ h ∈ loads b, h.segment.kind = 1 ∧ h.flags = 5 ∧
      h.segment.vaddr ≤ number b 24 8 ∧ number b 24 8 < h.segment.vaddr + h.segment.filesz := by
  obtain ⟨p,m,id,exec,file,inside⟩ := scope.2.2.1
  obtain ⟨⟨_,_,_,_,start,_⟩,_,_,_,houses⟩ := ok.1
  obtain ⟨h,a,kind,perm,lo,span,_⟩ := (houses p m).load (by omega)
  simp only [file,Bool.false_eq_true,ite_false] at span
  have hi := span.1
  rw [start]
  unfold target
  rw [id] at lo hi
  have there := same_role a (by rw [perm,exec]; decide)
  exact ⟨h,there,kind,perm.trans exec,
    Nat.le_trans lo (Nat.le_add_right ..), Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) hi⟩

/-- Discover the placement without trusting the provider of the image. -/
def auditImage (j : Job) (b : ByteArray) : ResultOf Layout := do
  let l ← placements j b
  if verifyAt j l b then return l
  else throw "observed bytes or load map do not implement current source"

theorem auditImage_iff (j : Job) (b : ByteArray) (l : Layout) :
    auditImage j b = .ok l ↔ placements j b = .ok l ∧ Implements j l b := by
  cases h : placements j b with
  | error => simp [auditImage,h,Bind.bind,Except.bind]
  | ok k =>
    by_cases good : verifyAt j k b = true <;>
      simp [auditImage,h,Bind.bind,Except.bind,Except.pure,pure,good,← verifyAt_iff]
    all_goals rintro rfl <;> simp [good]

theorem audited_link {r : Request} {ref : ByteArray} {l : Layout}
    (built : link r = .ok ref) (parsed : prepare r = .ok j)
    (pass : auditImage j b = .ok l) :
    Implements j (layout j) ref ∧ Implements j l b ∧
    Agree j.source (observed j.source (layout j) ref) (observed j.source l b) := by
  obtain ⟨_,h,first⟩ := linked built
  rw [parsed] at h
  cases h
  have second := ((auditImage_iff ..).mp pass).2
  exact ⟨first,second,agree first.2 second.2⟩

end LinkReference

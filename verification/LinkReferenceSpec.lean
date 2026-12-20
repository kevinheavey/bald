import LinkReferenceAgreement

/-! The loader-facing contract has no canonical literals for file offsets,
load addresses or section order. A validated producer and the reference
constructor can therefore meet the same contract at different layouts. -/
namespace LinkReference
open LinkLayout LinkPlan LinkObjects Relr.Mapping Relr.Elf

/-- The two coordinates must describe the very same bytes of a load. -/
def Houses (p : Part) (base : Base) (h : Program) : Prop :=
  let seg := h.segment
  seg.kind = 1 ∧ h.flags = partPermissions p ∧
  seg.vaddr ≤ base.address ∧
  (if p.zeroFill then
    seg.vaddr + seg.filesz ≤ base.address ∧ base.address + p.size ≤ seg.vaddr + seg.memsz
   else
    base.address + p.size ≤ seg.vaddr + seg.filesz ∧
    base.file = seg.offset + (base.address - seg.vaddr)) ∧
  base.address % (max 1 p.alignment) = 0

instance (p : Part) (base : Base) (h : Program) : Decidable (Houses p base h) := by
  unfold Houses
  infer_instance

def Static (size : Nat) (h : Program) : Prop :=
  let seg := h.segment
  seg.kind ≠ 2 ∧ seg.kind ≠ 3 ∧
  (seg.kind = 0x6474e551 → h.flags = 6) ∧
  (seg.kind = 1 →
    seg.offset + seg.filesz ≤ size ∧ seg.filesz ≤ seg.memsz ∧
    seg.vaddr + seg.memsz < 2^47 ∧ seg.offset % page = seg.vaddr % page ∧
    (h.flags = 4 ∨ h.flags = 5 ∨ h.flags = 6) ∧
    h.align &&& (h.align-1) = 0 ∧
    seg.offset % max 1 h.align = seg.vaddr % max 1 h.align)

instance (n : Nat) (h : Program) : Decidable (Static n h) := by
  unfold Static
  infer_instance

def NextLoad (h k : Program) : Prop :=
  h.segment.kind = 1 → k.segment.kind = 1 →
    up (h.segment.vaddr + h.segment.memsz) ≤ k.segment.vaddr ∧
      (h.segment.offset + h.segment.filesz ≤ k.segment.offset ∨
        k.segment.offset + k.segment.filesz ≤ h.segment.offset)

instance (h k : Program) : Decidable (NextLoad h k) := by
  unfold NextLoad
  infer_instance

def Header (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  number b 0 8 % 2^56 = 0x00010102464c457f ∧
  number b 16 2 = 2 ∧ number b 18 2 = 62 ∧ number b 20 4 = 1 ∧
  number b 24 8 = target l j.start ∧
  number b 52 2 = 64 ∧ number b 54 2 = 56 ∧
  64 ≤ number b 32 8 ∧ number b 32 8 + 56 * number b 56 2 ≤ b.size ∧
  0 < number b 56 2 ∧ 56 * number b 56 2 ≤ 65536 ∧
  b.size ≤ limit

instance (j : Job) (l : Layout) (b : ByteArray) : Decidable (Header j l b) := by
  unfold Header
  infer_instance

def Mapping (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  Header j l b ∧ Positioned j l ∧
  (∀ h ∈ loads b, Static b.size h) ∧ (loads b).Pairwise NextLoad ∧
  ∀ p ∈ j.parts, ∃ h ∈ loads b, Houses p (atId l p.block.id) h

instance (j : Job) (l : Layout) (b : ByteArray) : Decidable (Mapping j l b) := by
  unfold Mapping
  infer_instance

def Implements (j : Job) (l : Layout) (b : ByteArray) :=
  Mapping j l b ∧ ValidAt j.source l b

/-- Given a placement witness, this decision procedure is exact. An
untrusted external witness can be validated just like a recovered one. -/
def verifyAt (j : Job) (l : Layout) (b : ByteArray) : Bool :=
  decide (Mapping j l b) && validateAt j.source l b

theorem verifyAt_iff (j : Job) (l : Layout) (b : ByteArray) :
    verifyAt j l b = true ↔ Implements j l b := by
  simp only [verifyAt,Implements,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff]

private theorem after_header (j : Job) : beginAt j ≤ endAt j := monotone ..

private theorem fits (j : Job) : fileEnd j ≤ (directory j).size := by
  simp only [Directory.size,directory,OutputTables.shoff,OutputTables.shstr,OutputTables.str,outputTables]
  omega

private theorem count (j : Job) : (programs j).length = j.parts.length + 2 := by
  have same := congrArg List.length (layout_exact j).1
  simp only [List.length_map] at same
  simp [programs,same]

private theorem translate_up (n : Nat) : up (origin + n) = origin + up n := by
  unfold up origin
  omega

private theorem order (j : Job) : (programs j).Pairwise NextLoad := by
  rw [programs,List.pairwise_append,List.singleton_append,List.pairwise_cons,List.pairwise_map]
  refine ⟨⟨?_,?_⟩,List.pairwise_singleton ..,?_⟩
  · intro x m
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
    have h := (within mem).1.1
    have disk := (within mem).2.1
    have a : beginAt j % page = 0 := (up_spec _).2.2
    intro _ _
    refine ⟨?_, .inl (by simpa using! disk)⟩
    change up (origin + beginAt j) ≤ origin + s.pos
    unfold up origin
    unfold page at a
    omega
  · refine List.Pairwise.imp ?_ (layout_exact j).2.1
    intro a b bounds _ _
    obtain ⟨h,disk⟩ := bounds
    refine ⟨?_, .inl (Nat.le_trans (up_spec _).1 disk)⟩
    change up (origin + a.pos + a.part.size) ≤ origin + b.pos
    rw [Nat.add_assoc,translate_up]
    exact Nat.add_le_add_left h origin
  · intro _ _ x h
    simp only [List.mem_singleton] at h
    subst x
    simp [NextLoad]

variable {j : Job} {b : ByteArray}

theorem implements (ok : Executable j b) (scope : Supported j) : Implements j (layout j) b := by
  have len : fileEnd j ≤ b.size := by rw [ok.1.1]; exact fits j
  have first : beginAt j ≤ b.size := Nat.le_trans (monotone ..) len
  have body : 64 + 56*(j.parts.length+2) ≤ b.size := Nat.le_trans (up_spec _).1 first
  have ident : number b 0 8 = 0x00010102464c457f :=
    headRead (c := ⟨0,8,0x00010102464c457f⟩) ok (by simp [elfHeader])
  have start : number b 32 8 = 64 :=
    headRead (c := ⟨32,8,64⟩) ok (by simp [elfHeader])
  have n : number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) ok (by simp [elfHeader])
  refine ⟨?_,ok.2⟩
  unfold Mapping Header
  rw [programTable ok,ident,start,n,count]
  refine ⟨⟨by decide,headRead (c := ⟨16,2,2⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨18,2,62⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨20,4,1⟩) ok (by simp [elfHeader]),entry ok,
    headRead (c := ⟨52,2,64⟩) ok (by simp [elfHeader]),
    headRead (c := ⟨54,2,56⟩) ok (by simp [elfHeader]),Nat.le_refl _,body,by omega,scope.2.1,
    by rw [ok.1.1]; exact scope.2.2.2.2.1⟩,positioned ok.2.placed,?_,order j,?_⟩
  · intro d mem
    have top := scope.1
    have power : page &&& (page - 1) = 0 := by decide
    have firstPage : 0 % page = origin % page := by decide
    rw [programs,List.mem_append,List.singleton_append,List.mem_cons,List.mem_singleton] at mem
    rcases mem with (rfl | m) | rfl
    · refine ⟨by simp,by simp,by simp,fun _ =>
        ⟨?_,Nat.le_refl _,?_,firstPage,Or.inl rfl,power,firstPage⟩⟩
      · simpa using first
      · change origin + beginAt j < 2^47
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (after_header j) _) top
    · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
      have cap := (layout_exact j).2.2 s ms
      have part : s.part ∈ j.parts := by
        rw [← (layout_exact j).1]
        exact List.mem_map_of_mem ms
      have perms := (scope.2.2.2.1 s.part part).1
      obtain ⟨_,aligned,bound⟩ := file_exact ms
      have same : s.file % page = (origin + s.pos) % page := by
        have pos := cap.2.1
        unfold page at aligned pos
        unfold page origin
        omega
      refine ⟨by simp [Slot.load],by simp [Slot.load],by simp [Slot.load],fun _ =>
        ⟨Nat.le_trans bound len,fileSize_le _,?_,same,perms,power,same⟩⟩
      change origin + s.pos + s.part.size < 2^47
      unfold Slot.stop at cap
      omega
    · simp [Static]
  · intro p h
    rw [← (layout_exact j).1] at h
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨d,addr,a,_,_⟩ := image_load ok s mem
    rw [programTable ok] at d
    rw [addr]
    have part : s.part ∈ j.parts := by
      rw [← (layout_exact j).1]
      exact List.mem_map_of_mem mem
    have ap : page ∣ s.base.address := by
      apply Nat.dvd_of_mod_eq_zero
      change (origin+s.pos) % page = 0
      unfold origin page at *
      omega
    refine ⟨_,d,rfl,rfl,Nat.le_refl _,?_,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (scope.2.2.2.1 _ part).2 ap)⟩
    cases h : s.part.zeroFill <;> simp [Slot.base,Slot.load,fileSize,h]

theorem linked {r : Request} (ok : link r = .ok b) :
    ∃ job, prepare r = .ok job ∧ Implements job (layout job) b := by
  obtain ⟨job,h,cert⟩ := link_correct ok
  exact ⟨job,h,implements cert (supported h)⟩

theorem executable_entry {l : Layout} (ok : Implements j l b) (scope : Supported j) :
    ∃ h ∈ loads b, h.segment.kind = 1 ∧ h.flags = 5 ∧
      h.segment.vaddr ≤ number b 24 8 ∧ number b 24 8 < h.segment.vaddr + h.segment.filesz := by
  obtain ⟨p,m,id,exec,file,inside⟩ := scope.2.2.1
  obtain ⟨⟨_,_,_,_,start,_⟩,_,_,_,houses⟩ := ok.1
  obtain ⟨h,a,kind,perm,lo,span,_⟩ := houses p m
  simp only [file,Bool.false_eq_true,ite_false] at span
  have hi := span.1
  rw [start]
  unfold target
  rw [id] at lo hi
  exact ⟨h,a,kind,perm.trans exec,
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

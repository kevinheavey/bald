import ParseHeader

/-! Tables that the parser casts from the file, and the checked header. The
casts are the only place where the proof relies on how rustc lays out a type:
`Layouts` says that each field is the little-endian number at its ELF offset. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Each element of the slice is the value of `n` bytes in a row. -/
def Rows {T : Type} (n : Nat) (R : List Std.U8 → T → Prop) (s : List Std.U8) (t : List T) : Prop :=
  t.length * n = s.length ∧ ∀ (i : Nat) (x : T), t[i]? = some x → R (field s (i*n) n) x

/-- A cast of bytes to this type succeeds only if they hold whole values. -/
structure Casts (σ : Type) [Foreign σ] [Calls σ] {T : Type} (pod : bytemuck.pod.Pod T) (n : Nat)
    (R : List Std.U8 → T → Prop) : Prop where
  size : ∀ m, core.mem.size_of (σ := σ) T = ok m → m.val = n
  tried : ∀ s t, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok (.Ok t) → Rows n R s.val t.val
  cast : ∀ s t, bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok t → Rows n R s.val t.val

structure EhdrOf (l : List Std.U8) (h : bald_elf_abi.Ehdr) : Prop where
  ident : h.e_ident.val = field l 0 16
  kind : h.e_type.val = unsigned (field l 16 2)
  machine : h.e_machine.val = unsigned (field l 18 2)
  flags : h.e_flags.val = unsigned (field l 48 4)

structure ShdrOf (l : List Std.U8) (h : bald_elf_abi.Shdr) : Prop where
  label : h.sh_name.val = unsigned (field l 0 4)
  kind : h.sh_type.val = unsigned (field l 4 4)
  flags : h.sh_flags.val = unsigned (field l 8 8)
  start : h.sh_offset.val = unsigned (field l 24 8)
  size : h.sh_size.val = unsigned (field l 32 8)
  link : h.sh_link.val = unsigned (field l 40 4)
  info : h.sh_info.val = unsigned (field l 44 4)
  align : h.sh_addralign.val = unsigned (field l 48 8)
  stride : h.sh_entsize.val = unsigned (field l 56 8)

structure SymOf (l : List Std.U8) (s : bald_elf_abi.Sym) : Prop where
  label : s.st_name.val = unsigned (field l 0 4)
  info : s.st_info.val = unsigned (field l 4 1)
  other : s.st_other.val = unsigned (field l 5 1)
  sect : s.st_shndx.val = unsigned (field l 6 2)
  value : s.st_value.val = unsigned (field l 8 8)
  size : s.st_size.val = unsigned (field l 16 8)

/-- The ELF records have the layout of the C structures that they mirror. -/
structure Layouts (σ : Type) [Foreign σ] [Calls σ] : Prop where
  ehdr : Casts σ bald_elf_abi.Ehdr.Insts.BytemuckPodPod 64 EhdrOf
  shdr : Casts σ bald_elf_abi.Shdr.Insts.BytemuckPodPod 64 ShdrOf
  sym : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf
  word : Casts σ U32.Insts.BytemuckPodPod 4 fun l x => x.val = unsigned l

/-- The table starts at this place of the file. -/
structure Table {T : Type} (n : Nat) (R : List Std.U8 → T → Prop) (d : List Std.U8) (p : Nat) (t : List T) : Prop where
  fits : p + t.length * n ≤ d.length
  row : ∀ (i : Nat) (x : T), t[i]? = some x → R (field d (p + i*n) n) x

theorem aligned_ok {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (c : Casts σ pod n R)
    {storage} {d : Slice Std.U8} {off : Std.U64} {count : Std.Usize} {what t}
    (h : bald_input_types.aligned_slice pod storage d off count what = ok (.Ok t)) (some_ : 0 < n) :
    t.val.length = count.val ∧ Table n R d.val off.val t.val := by
  unfold bald_input_types.aligned_slice at h
  peel h with r fits
  peel h with r1 kept
  pass h with p e
  subst e
  obtain rfl := mapped kept
  peel h with m size
  have size := c.size m size
  peel h with o stop
  cases o with
  | none => reject h
  | some z =>
    dsimp only at h
    peel h with s cut
    peel h with r2 tried
    have rows : Rows n R s.val t.val := by
      cases r2 with
      | Ok u =>
        have := same h
        cases this
        exact c.tried _ _ tried
      | Err _ =>
        dsimp only at h
        peel h with s1 copied
        peel h with u cast
        have := same h
        cases this
        obtain rfl : s = s1 := same copied
        exact c.cast _ _ cast
    unfold bald_binary_read.array_end at stop
    peel stop with o total
    pick stop with b e
    subst e
    obtain ⟨sum,le⟩ := range_ok stop
    have product := Usize.checked_mul_bv_spec count m
    rw [same total] at product
    have product := product.2.1
    obtain ⟨_,_,eq⟩ := cut_ok cut
    have len : s.val.length = count.val * n := by
      rw [eq,← size]
      simp [field]
      omega
    have count_ : t.val.length = count.val := Nat.eq_of_mul_eq_mul_right some_ (rows.1.trans len)
    have start := usize_ok fits
    refine ⟨count_,by rw [count_,← start,← size]; omega,?_⟩
    intro i x here
    have lt : i < t.val.length := (List.getElem?_eq_some_iff.mp here).choose
    have room : i*n + n ≤ count.val * n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have := rows.2 i x here
    rwa [eq,field_field _ _ _ _ _ (by rw [size] at product; omega),start] at this

/-- What the reference checks in the header before it reads anything else. -/
structure Plain (b : ByteArray) : Prop where
  elf64 : number b 4 1 = 2
  little : number b 5 1 = 1
  machine : number b 18 2 = 62
  start : number b 40 8 ≠ 0
  count : Relr.Elf.Objects.sectionCount b ≠ 0

private theorem entry {d : Slice Std.U8} {k v} (h : Slice.index_usize d k = ok v) :
    v.val = number (bytes d.val) k.val 1 ∧ k.val < d.val.length := by
  have lt : k.val < d.val.length := by
    by_contra no
    simp [Slice.index_usize,no] at h
  have : v = d.val[k.val] := by simpa [Slice.index_usize,lt,eq_comm] using h
  rw [LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ lt,this]
  exact ⟨by simp [unsigned],lt⟩

theorem pair_number (l : List Std.U8) (p : Nat) (h : p+2 ≤ l.length) :
    number (bytes l) p 2 = number (bytes l) p 1 + 256 * number (bytes l) (p+1) 1 := by
  rw [LinkFields.number_unsigned _ _ _ h,LinkFields.number_unsigned _ _ _ (by omega),
    LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ (by omega),Stub.single _ _ (by omega)]
  have cons : l.drop p = l[p] :: l[p+1] :: l.drop (p+2) := by
    rw [List.drop_eq_getElem_cons (show p < l.length by omega),
      List.drop_eq_getElem_cons (show p+1 < l.length by omega)]
  simp only [field]
  rw [cons]
  simp only [List.take_succ_cons,List.take_zero,unsigned,Nat.mul_zero,Nat.add_zero]

theorem not_power {d : Slice Std.U8} {p} (plain : Plain (bytes d.val)) (power : bald_input_elf32.names_ppc64 d = ok p) :
    p = false := by
  unfold bald_input_elf32.names_ppc64 at power
  rcases tested power with ⟨_,power⟩ | ⟨_,power⟩
  case inr => exact (same power).symm
  peel power with x hx
  peel power with y hy
  peel power with z hz
  rw [← same power,← same hz]
  obtain ⟨x_,_⟩ := entry hx
  obtain ⟨y_,room⟩ := entry hy
  have pair := pair_number d.val 18 (by simp at room; omega)
  rw [plain.machine] at pair
  simp at x_ y_
  rw [← x_,← y_] at pair
  rw [decide_eq_false_iff_not]
  intro eq
  have : (core.num.U16.from_le_bytes (Array.make 2#usize [x,y])).val = 21 := by
    rw [eq]
    simp [bald_elf_types.EM_PPC64]
  rw [Stub.word16] at this
  simp [unsigned,Array.make] at this
  omega

/-- An x86-64 object does not need another form. -/
theorem native_needs {d : Slice Std.U8} {b} (plain : Plain (bytes d.val))
    (needs : bald_input_elf32.needs_transcoding (σ := σ) d = ok b) : b = false := by
  unfold bald_input_elf32.needs_transcoding at needs
  rcases tested needs with ⟨_,needs⟩ | ⟨_,needs⟩
  case inr => exact (same needs).symm
  peel needs with s cut
  peel needs with m magic
  rcases tested needs with ⟨_,needs⟩ | ⟨_,needs⟩
  case inr => exact (same needs).symm
  peel needs with c cls
  have cls := (entry cls).1
  simp only [show (4#usize : Std.Usize).val = 4 by rfl,plain.elf64] at cls
  rcases tested needs with ⟨yes,needs⟩ | ⟨_,needs⟩
  · rw [yes] at cls
    simp [bald_elf_types.ELFCLASS32] at cls
  peel needs with o order
  have order := (entry order).1
  simp only [show (5#usize : Std.Usize).val = 5 by rfl,plain.little] at order
  rcases tested needs with ⟨yes,needs⟩ | ⟨_,needs⟩
  · rw [yes] at order
    simp [bald_elf_types.ELFDATA2MSB] at order
  peel needs with p power
  cases not_power plain power
  exact (same needs).symm

/-- An x86-64 object is read as it is. -/
theorem native_ok {par storage what} {d e : Slice Std.U8} (plain : Plain (bytes d.val))
    (h : bald_input_parse_tables.native_image (σ := σ) par storage what d = ok (.Ok e)) : e = d := by
  unfold bald_input_parse_tables.native_image at h
  peel h with b needs
  obtain rfl := native_needs plain needs
  cases same h
  rfl

/-- What the header parser returns. -/
structure HeadersOf (d : Slice Std.U8) (hs : bald_input_parse_tables.Headers) : Prop where
  data : hs.data = d
  ehdr : EhdrOf (field d.val 0 64) hs.ehdr
  count : hs.sections.val.length = Relr.Elf.Objects.sectionCount (bytes d.val)
  sections : Table 64 ShdrOf d.val (number (bytes d.val) 40 8) hs.sections.val
  names : NamesAt d (number (bytes d.val) 40 8) (Relr.Elf.Objects.sectionCount (bytes d.val))
    (Relr.Elf.Objects.sectionNames (bytes d.val)) hs.shstrtab

theorem headers_ok (layouts : Layouts σ) {par storage what} {d : Slice Std.U8} {hs} (plain : Plain (bytes d.val))
    (h : bald_input_parse_tables.parse_headers (σ := σ) par storage what d = ok (.Ok hs)) : HeadersOf d hs := by
  unfold bald_input_parse_tables.parse_headers at h
  peel h with r image
  pass h with e eq
  subst eq
  obtain rfl : d = e := (native_ok plain image).symm
  peel h with r1 _r1
  pass h with u eq
  peel h with r2 parsed
  cases r2 with
  | Err x => cases x <;> reject h
  | Ok v =>
    dsimp only at h
    have view := view_ok plain.start plain.count parsed
    peel h with r3 first
    pass h with t eq
    subst eq
    peel h with eh pick_
    skip h with _k
    obtain ⟨len,head⟩ := aligned_ok layouts.ehdr first (by decide)
    have ehdr : EhdrOf (field d.val 0 64) eh := by
      have := head.row 0 eh (by
        have lt : (0#usize : Std.Usize).val < t.val.length := by rw [len]; simp
        have : eh = t.val[(0#usize : Std.Usize).val] := by
          simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem lt] at pick_
          exact (same pick_).symm
        rw [this]
        exact List.getElem?_eq_getElem lt)
      simpa using this
    have size : 64 ≤ d.val.length := by
      have := head.fits
      rw [len] at this
      simpa using this
    have x64 : eh.e_machine.val = 62 := by
      rw [ehdr.machine,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by omega)]
      exact plain.machine
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    case inr => simp at no; scalar_tac
    peel h with a arch
    skip h with _a
    peel h with n count
    peel h with u1 _u1
    peel h with off start
    peel h with wide cast
    peel h with r4 rows
    peel h with r5 kept
    pass h with secs eq
    subst eq
    obtain ⟨zero,_⟩ | ⟨_,h⟩ := tested h
    · rw [zero] at x64
      simp at x64
    peel h with names same_
    have := same h
    cases this
    obtain rfl := mapped kept
    obtain ⟨many,table⟩ := aligned_ok layouts.shdr rows (by decide)
    have count : v.section_headers.len = n := same count
    have start : v.section_table_offset = off := same start
    have from_ : wide.val = number (bytes d.val) 40 8 := by
      rw [← same cast,← start,widened64,view.start]
    rw [from_] at table
    have shown : v.section_names = names := same same_
    exact ⟨rfl,ehdr,by dsimp only; rw [many,← count,view.count],table,shown ▸ view.names⟩

#print axioms headers_ok

end bald_input_parse

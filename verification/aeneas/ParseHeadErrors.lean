import ParseRefuse

/-! What the parser refuses in the ELF header. For an object that the
reference reads, only the table of section names can be at fault. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs sectionCount sectionNames)
open LinkReference.Equivalence (Malformed Enclosed)
open bald_elf_abi (Shdr)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- More fields of the header that the reference checks. -/
structure Formal (b : ByteArray) : Prop where
  magic : number b 0 4 = 0x464c457f
  ident : number b 5 2 = 0x101
  version : number b 20 4 = 1
  header : number b 52 2 = 64
  entry : number b 58 2 = 64
  room : number b 40 8 + 64 * sectionCount b ≤ b.size

omit [Foreign σ] [Calls σ] in
theorem formal_of {b f} (ok : readInfoAs 8 1 b = .ok f) : Formal b := by
  obtain ⟨_,header,more⟩ := LinkObjects.bind_read ok
  have hdr := LinkObjects.checked header
  simp at hdr
  obtain ⟨_,limits,more⟩ := LinkObjects.bind_read more
  simp only [show (8 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at more
  have lim := LinkObjects.checked limits
  simp [Relr.Elf.Objects.indexedFile] at lim
  obtain ⟨_,magic,_,ident,_,_,version,header,entry⟩ := hdr
  exact ⟨magic,ident,version,header,entry,lim.2.2.2.1⟩

/-- The section of names breaks a rule of the parser. -/
def Nameless (d : Slice Std.U8) (p index : Nat) : Prop :=
  index ≠ 0 ∧ (number (bytes d.val) (p+index*64+4) 4 ≠ 3 ∨
    ¬Bounded (field d.val (number (bytes d.val) (p+index*64+24) 8) (number (bytes d.val) (p+index*64+32) 8)))

omit [Foreign σ] [Calls σ] in
theorem missing {α ε : Type} {o : Option α} {e e' : ε} (h : core.option.Option.ok_or o e = ok (.Err e')) : o = none := by
  cases o <;> simp [core.option.Option.ok_or] at h ⊢

theorem unmapped {α ε ε' F : Type} {inst : core.ops.function.FnOnce F ε ε'} {r : core.result.Result α ε} {f e'}
    (h : core.result.Result.map_err inst r f = ok (.Err e')) : ∃ e, r = .Err e := by
  cases r with
  | Ok a => simp [core.result.Result.map_err] at h
  | Err e => exact ⟨e,rfl⟩

theorem unbounded {s : Slice Std.U8} (h : bald_binary_read.nul_strings.nul_bounded s = ok false) : ¬Bounded s.val := by
  rintro ⟨a,b⟩
  unfold bald_binary_read.nul_strings.nul_bounded at h
  peel h with x first
  simp only [core.slice.Slice.first] at first
  have first : x = some 0#u8 := by rw [← a]; exact (same first).symm
  subst first
  peel h with y one
  simp [core.option.Option.is_some_and,
    bald_binary_read.nul_strings.nul_bounded.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once] at one
  subst one
  simp only [↓reduceIte] at h
  peel h with z last
  simp only [core.slice.Slice.last] at last
  have last : z = some 0#u8 := by rw [← b]; exact (same last).symm
  subst last
  simp [core.option.Option.is_some_and,
    bald_binary_read.nul_strings.nul_bounded.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once] at h

theorem range_gone {d : Slice Std.U8} {p : Nat} {hd : bald_elf64_view.SectionHeader} (at_ : At d p hd.record) {n : Std.Usize}
    (h : bald_elf64_view.SectionHeader.file_range hd n = ok none) :
    n.val < number (bytes d.val) (p+24) 8 + number (bytes d.val) (p+32) 8 := by
  have small := n.hBounds
  unfold bald_elf64_view.SectionHeader.file_range at h
  peel h with i off
  have a := u64_ok at_ off
  simp at a
  peel h with r0 fits
  cases r0 with
  | Err e => have := usize_high fits; scalar_tac
  | Ok x =>
    peel h with o kept
    cases same kept
    peel h with cf go
    cases same go
    peel h with j size
    have b := u64_ok at_ size
    simp at b
    peel h with r1 fits1
    cases r1 with
    | Err e => have := usize_high fits1; scalar_tac
    | Ok y =>
      peel h with o1 kept1
      cases same kept1
      peel h with cf go
      cases same go
      have x_ := usize_ok fits
      have y_ := usize_ok fits1
      peel h with o2 sum
      have total := Usize.checked_add_bv_spec x y
      rw [same sum] at total
      peel h with o3 kept2
      cases o2 with
      | none => simp at total; scalar_tac
      | some w =>
        simp only [core.option.Option.filter] at kept2
        peel kept2 with keep test
        simp [bald_elf64_view.SectionHeader.file_range.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once] at test
        have total := total.2.1
        by_cases le : w.val ≤ n.val
        · have : keep = true := by rw [← test]; simpa using le
          subst this
          cases same kept2
          peel h with cf go
          cases same go
          cases same h
        · omega

theorem names_err {d : Slice Std.U8} {p : Nat} {t : bald_binary_read.FixedRecordTable 64#usize}
    (at_ : TableAt d p t) {i e} (lt : i.val < t.len.val)
    (inside : i.val ≠ 0 → number (bytes d.val) (p+i.val*64+4) 4 = 3 →
      number (bytes d.val) (p+i.val*64+24) 8 + number (bytes d.val) (p+i.val*64+32) 8 ≤ d.val.length)
    (h : bald_elf64_view.section_name_table d t i = ok (.Err e)) : Nameless d p i.val := by
  unfold bald_elf64_view.section_name_table at h
  split at h
  · cases same h
  rename_i ne
  have number_ : i.val ≠ 0 := by scalar_tac
  refine ⟨number_,?_⟩
  peel h with o got_
  cases o with
  | none =>
    exfalso
    unfold bald_binary_read.FixedRecordTable.get at got_
    split at got_
    · scalar_tac
    peel got_ with k mul
    have room : i.val * 64 + 64 ≤ t.len.val * 64 := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lt
    have fits := at_.fits
    simp only [show (64#usize : Std.Usize).val = 64 by simp] at fits
    have k_ : k.val = i.val * 64 := by
      have : k.val = i.val * (64#usize : Std.Usize).val := by
        have : i.val * (64#usize : Std.Usize).val ≤ d.val.length := by simp; omega
        product mul in_slice d
      simpa using this
    have short := record_none got_
    rw [at_.bytes] at short
    simp [field] at short
    omega
  | some r =>
    obtain ⟨_,here⟩ := row_ok at_ got_
    peel h with count_ _c
    peel h with r0 some_
    cases same some_
    peel h with cf go
    cases same go
    peel h with hd made
    obtain rfl := same made
    peel h with ty kind
    have kind := u32_ok here kind
    simp only [show (64#usize : Std.Usize).val = 64 by simp] at here kind
    obtain ⟨other,_⟩ | ⟨three,h⟩ := tested h
    · refine .inl fun three => ?_
      have : ty = bald_elf_types.SHT_STRTAB := by
        apply UScalar.eq_of_val_eq
        rw [kind]
        simp [bald_elf_types.SHT_STRTAB]
        simpa using three
      rw [this] at other
      simp at other
    peel h with o1 range
    peel h with r1 some_
    peel h with cf go
    obtain ⟨r,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · obtain rfl := supplied some_
      peel h with s cut
      peel h with b test
      obtain ⟨_,h⟩ | ⟨no,_⟩ := tested h
      · cases same h
      obtain rfl : b = false := by simpa using no
      obtain ⟨from_,to_⟩ := range_of (p := p+i.val*64) here range
      obtain ⟨le,fits,eq⟩ := cut_ok cut
      have := unbounded test
      rw [eq,show r.end.val - r.start.val = number (bytes d.val) (p+i.val*64+32) 8 by omega,from_] at this
      exact .inr this
    · exfalso
      obtain rfl := missing some_
      have := range_gone (p := p+i.val*64) here range
      have three : ty.val = 3 := by
        have : ty = bald_elf_types.SHT_STRTAB := by simpa only [bne_iff_ne,ne_eq,not_not] using three
        rw [this]
        simp [bald_elf_types.SHT_STRTAB]
      rw [kind] at three
      have := inside number_ (by simpa using three)
      simp only [show (d.len).val = d.val.length by simp] at *
      omega

theorem array_none {d : Slice Std.U8} {off n m : Std.Usize} (h : bald_binary_read.array_end d off n m = ok none) :
    d.val.length < off.val + n.val * m.val := by
  have small := d.property
  unfold bald_binary_read.array_end at h
  peel h with o total
  have product := Usize.checked_mul_bv_spec n m
  rw [same total] at product
  peel h with cf go
  cases o with
  | none => simp at product; scalar_tac
  | some v =>
    cases same go
    have := range_none h
    rw [product.2.1] at this
    exact this

theorem table_none {d : Slice Std.U8} {off n : Std.Usize}
    (h : bald_binary_read.FixedRecordTable.new 64#usize d off n = ok none) : d.val.length < off.val + n.val * 64 := by
  unfold bald_binary_read.FixedRecordTable.new at h
  split at h
  · scalar_tac
  peel h with o stop
  cases o with
  | none => simpa using array_none stop
  | some z =>
    peel h with cf go
    cases same go
    peel h with s cut
    cases same h

/-- The table of sections of a file that has it all. -/
theorem records_err {d : Slice Std.U8} {off : Std.Usize} {n : Std.U16} {e} (start : off.val ≠ 0) {count : Nat} (some_ : count ≠ 0)
    (count_ : count = if n.val = 0 then number (bytes d.val) (off.val+32) 8 else n.val)
    (room : off.val + 64*count ≤ d.val.length)
    (h : bald_elf64_view.section_records d off n = ok (.Err e)) : False := by
  have small := d.property
  have direct {m : Std.Usize} {o} (same_ : m.val = count) (made : bald_binary_read.FixedRecordTable.new 64#usize d off m = ok o)
      (h : core.option.Option.ok_or o bald_elf64_view.Error.SectionHeadersOutOfBounds = ok (.Err e)) : False := by
    obtain rfl := missing h
    have := table_none made
    omega
  unfold bald_elf64_view.section_records at h
  split at h
  · rename_i zero
    have zero_ : n.val = 0 := by rw [zero]; rfl
    rw [ite_eq_left zero_] at count_
    split at h
    · peel h with o first
      peel h with r some_
      peel h with cf go
      obtain ⟨fr,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · obtain rfl := supplied some_
        peel h with i size
        have size := u64_ok (record_ok first) size
        simp at size
        peel h with r1 fits
        peel h with r2 kept
        peel h with cf go
        obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
        · obtain rfl := mapped kept
          peel h with o1 made
          exact direct (by rw [usize_ok fits,size,count_]) made h
        · obtain ⟨_,rfl⟩ := unmapped kept
          have := usize_high fits
          rw [size,← count_] at this
          omega
      · obtain rfl := missing some_
        have := record_none first
        simp at this
        omega
    · rename_i none_
      have : off.val = 0 := by simpa using none_
      omega
  · rename_i some_
    peel h with m same_
    peel h with o made
    have : n.val ≠ 0 := by scalar_tac
    rw [ite_eq_right this] at count_
    exact direct (by rw [← same same_,core.convert.num.FromUsizeU16.from_val_eq,count_]) made h

omit [Calls σ] in
theorem magic_ok {d : Slice Std.U8} {fr : bald_binary_read.FixedRecord 64#usize} (at_ : At d 0 fr) {a s b}
    (magic : number (bytes d.val) 0 4 = 0x464c457f)
    (ha : bald_binary_read.FixedRecord.impl.bytes fr = ok a)
    (hs : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := 4#usize } = ok s)
    (hb : core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s bald_elf_types.ELF_MAGIC = ok b) : b = false := by
  obtain ⟨room,rows⟩ := at_
  simp only [show (64#usize : Std.Usize).val = 64 by simp] at room rows
  rw [LinkFields.number_unsigned _ _ _ (by omega)] at magic
  obtain ⟨w,x,y,z,l,all⟩ : ∃ w x y z l, d.val = w :: x :: y :: z :: l := by
    match d.val,room with
    | w :: x :: y :: z :: l,_ => exact ⟨w,x,y,z,l,rfl⟩
    | [],h | [_],h | [_,_],h | [_,_,_],h => simp at h
  rw [all] at magic rows
  simp only [field,List.drop_zero,List.take_succ_cons,List.take_zero,unsigned] at magic
  have hw := w.hBounds
  have hx := x.hBounds
  have hy := y.hBounds
  have hz := z.hBounds
  simp only [UScalarTy.numBits] at hw hx hy hz
  have wv : w = 127#u8 := UScalar.eq_of_val_eq (by simp; omega)
  have xv : x = 69#u8 := UScalar.eq_of_val_eq (by simp; omega)
  have yv : y = 76#u8 := UScalar.eq_of_val_eq (by simp; omega)
  have zv : z = 70#u8 := UScalar.eq_of_val_eq (by simp; omega)
  subst wv xv yv zv
  have bytes_ : a.val = field (127#u8 :: 69#u8 :: 76#u8 :: 70#u8 :: l) 0 64 := by
    simp only [bald_binary_read.FixedRecord.impl.bytes] at ha
    rw [← same ha]
    exact rows
  have front : s.val = [127#u8,69#u8,76#u8,70#u8] := by
    have hs : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 4#usize } a.to_slice = ok s := hs
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs
    split at hs
    · rw [← same hs]
      simp [bytes_,field]
    · simp at hs
  unfold core.array.equality.SliceArray.ne core.array.equality.SliceArray.eq at hb
  simp only [front,bald_elf_types.ELF_MAGIC] at hb
  simpa [Array.make,core.cmp.PartialEqU8] using hb.symm

theorem view_err (layout : Casts σ bald_elf_abi.Shdr.Insts.BytemuckPodPod 64 ShdrOf) {d : Slice Std.U8} {e} (plain : Plain (bytes d.val)) (formal : Formal (bytes d.val))
    (start : 64 ≤ number (bytes d.val) 40 8) (names : sectionNames (bytes d.val) < sectionCount (bytes d.val))
    (inside : sectionNames (bytes d.val) ≠ 0 → number (bytes d.val) (number (bytes d.val) 40 8 + sectionNames (bytes d.val)*64+4) 4 = 3 →
      number (bytes d.val) (number (bytes d.val) 40 8 + sectionNames (bytes d.val)*64+24) 8 +
        number (bytes d.val) (number (bytes d.val) 40 8 + sectionNames (bytes d.val)*64+32) 8 ≤ d.val.length)
    (h : bald_elf64_view.Elf64View.parse (σ := σ) d = ok (.Err e)) :
    Nameless d (number (bytes d.val) 40 8) (sectionNames (bytes d.val)) := by
  have room := formal.room
  rw [bytes_size] at room
  have some_ := plain.count
  have small := d.property
  unfold bald_elf64_view.Elf64View.parse at h
  peel h with o first
  peel h with r got_
  peel h with cf go
  obtain ⟨fr,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    obtain rfl := missing got_
    have := record_none first
    simp at this
    omega
  obtain rfl := supplied got_
  have at_ := record_ok first
  simp only [show (0#usize : Std.Usize).val = 0 by simp] at at_
  peel h with a ha
  peel h with s hs
  peel h with b hb
  obtain rfl := magic_ok at_ formal.magic ha hs hb
  simp only [Bool.false_eq_true,↓reduceIte] at h
  peel h with i1 h1
  have v1 := u8_ok at_ h1
  simp only [show (4#usize : Std.Usize).val = 4 by simp,Nat.zero_add,plain.elf64] at v1
  have : i1 = bald_elf_types.ELFCLASS64 := UScalar.eq_of_val_eq (by rw [v1]; simp [bald_elf_types.ELFCLASS64])
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  -- The two bytes of the identification that the reference reads as one number.
  have pair : number (bytes d.val) 5 2 = number (bytes d.val) 5 1 + 256 * number (bytes d.val) 6 1 := by
    simp [number,Relr.Store.read,List.range_succ,Relr.value]
  rw [formal.ident,plain.little] at pair
  peel h with i2 h2
  have v2 := u8_ok at_ h2
  simp only [show (5#usize : Std.Usize).val = 5 by simp,Nat.zero_add,plain.little] at v2
  have : i2 = bald_elf_types.ELFDATA2LSB := UScalar.eq_of_val_eq (by rw [v2]; simp [bald_elf_types.ELFDATA2LSB])
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  peel h with i3 h3
  have v3 := u8_ok at_ h3
  simp only [show (6#usize : Std.Usize).val = 6 by simp,Nat.zero_add] at v3
  have : i3 = 1#u8 := UScalar.eq_of_val_eq (by rw [v3]; simp; omega)
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  peel h with i4 h4
  have v4 := u32_ok at_ h4
  simp only [show (20#usize : Std.Usize).val = 20 by simp,Nat.zero_add,formal.version] at v4
  have : i4 = 1#u32 := UScalar.eq_of_val_eq (by rw [v4]; simp)
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  peel h with i5 h5
  have v5 := u16_ok at_ h5
  simp only [show (52#usize : Std.Usize).val = 52 by simp,Nat.zero_add,formal.header] at v5
  have : i5 = 64#u16 := UScalar.eq_of_val_eq (by rw [v5]; simp)
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  peel h with off hoff
  have voff := u64_ok at_ hoff
  simp only [show (40#usize : Std.Usize).val = 40 by simp,Nat.zero_add] at voff
  peel h with r1 fits
  peel h with r2 kept
  peel h with cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    obtain ⟨_,rfl⟩ := unmapped kept
    have := usize_high fits
    omega
  obtain rfl := mapped kept
  have off_ : x.val = number (bytes d.val) 40 8 := by rw [usize_ok fits,voff]
  have ne : ¬x = 0#usize := by intro e; rw [e] at off_; simp at off_; omega
  have some' : (x != 0#usize) = true := by simpa using ne
  peel h with sz hsz
  have vsz := u16_ok at_ hsz
  simp only [show (58#usize : Std.Usize).val = 58 by simp,Nat.zero_add,formal.entry] at vsz
  rw [ite_eq_left some'] at h
  peel h with w1 w1_
  peel h with w2 w2_
  have w2_ : core.mem.size_of (σ := σ) Shdr = ok w2 := by
    unfold bald_elf64_view.ELF64_SECTION_HEADER_SIZE at w2_
    exact w2_
  have : w1 = w2 := by
    apply UScalar.eq_of_val_eq
    rw [layout.size w2 w2_,← same w1_,UScalar.cast_val_eq,vsz]
    exact Nat.mod_eq_of_lt (by have := (64#usize : Std.Usize).hBounds; simpa using this)
  subst this
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  peel h with n hn
  have vn := u16_ok at_ hn
  simp only [show (60#usize : Std.Usize).val = 60 by simp,Nat.zero_add] at vn
  rw [ite_eq_right ne,ite_eq_left some'] at h
  obtain ⟨low,_⟩ | ⟨_,h⟩ := tested h
  · have : x.val < (64#usize : Std.Usize).val := low
    simp at this
    omega
  have count_ : sectionCount (bytes d.val) = if n.val = 0 then number (bytes d.val) (x.val+32) 8 else n.val := by
    rw [off_,vn,sectionCount]
    simp
  peel h with r3 records
  peel h with cf go
  obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (records_err (by omega) some_ count_ (by omega) records).elim
  obtain ⟨table,len⟩ := rows_ok (by omega) records
  rw [← count_] at len
  peel h with k hk
  have vk := u16_ok at_ hk
  simp only [show (62#usize : Std.Usize).val = 62 by simp,Nat.zero_add] at vk
  peel h with idx hidx
  have which := names_index table (by omega) hidx
  rw [off_,vk] at which
  have which : idx.val = sectionNames (bytes d.val) := by rw [which]; simp [sectionNames]
  peel h with r4 named
  peel h with cf go
  obtain ⟨nm,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · peel h with m1 _m1
    peel h with m2 _m2
    cases same h
  · rw [off_] at table
    have := names_err table (by omega) (by rw [which]; exact inside) named
    rwa [which] at this

/-- An aligned table that the file does not hold. -/
theorem aligned_err {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (c : Casts σ pod n R)
    {storage} {d : Slice Std.U8} {off : Std.U64} {count : Std.Usize} {what e}
    (h : bald_input_types.aligned_slice pod storage d off count what = ok (.Err e)) : d.val.length < off.val + count.val * n := by
  have small := d.property
  unfold bald_input_types.aligned_slice at h
  peel h with r fits
  peel h with r1 kept
  peel h with cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · obtain rfl := mapped kept
    peel h with m size
    have size := c.size m size
    peel h with o stop
    cases o with
    | none =>
      have := array_none stop
      rwa [usize_ok fits,size] at this
    | some z =>
      dsimp only at h
      peel h with s cut
      peel h with r2 tried
      cases r2 with
      | Ok u => cases same h
      | Err _ =>
        dsimp only at h
        peel h with s1 copied
        peel h with u cast
        cases same h
  · obtain ⟨_,rfl⟩ := unmapped kept
    have := usize_high fits
    omega

omit [Foreign σ] [Calls σ] in
/-- A table that starts and ends with a zero byte in the reference's words. -/
theorem enclosed_bounded {d : Slice Std.U8} {s : Relr.Elf.Objects.Section} (fits : s.start + s.size ≤ d.val.length)
    (h : Enclosed (bytes d.val) s) : Bounded (field d.val s.start s.size) := by
  obtain ⟨some_,a,b⟩ := h
  rw [byte_at (by omega)] at a b
  have len : (field d.val s.start s.size).length = s.size := by simp [field]; omega
  constructor
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    refine congrArg some (UScalar.eq_of_val_eq ?_)
    simpa [field] using a
  · rw [List.getLast?_eq_getElem?,len,List.getElem?_eq_getElem (by omega)]
    refine congrArg some (UScalar.eq_of_val_eq ?_)
    simp only [field,List.getElem_take,List.getElem_drop]
    rw [show (0#u8 : Std.U8).val = 0 by simp,← b]
    congr 2
    omega

/-- The header parser returns an error only for a file of 4 GiB, or for one with a bad table of section names. -/
theorem headers_refuse (layouts : Layouts σ) {par storage what} {d : Slice Std.U8} {e f}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : parse_headers (σ := σ) par storage what d = ok (.Err e)) : Malformed (bytes d.val) f := by
  obtain ⟨head,_,inside⟩ := header_of ok_
  have formal := formal_of ok_
  have start := head.start
  have some_ := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  have room := formal.room
  rw [bytes_size] at room
  unfold parse_headers at h
  peel h with r image
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    -- An x86-64 object is not converted.
    exfalso
    unfold native_image at image
    peel image with b needs
    obtain rfl := native_needs plain needs
    cases same image
  obtain rfl : v = d := native_ok plain image
  peel h with r1 compact
  peel h with cf go
  obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    refine .huge ?_
    unfold bald_input_scan.validate_compact_object at compact
    peel compact with top max
    obtain ⟨big,_⟩ | ⟨_,compact⟩ := tested compact
    · have : top.val ≤ v.val.length := big
      rw [← same max,widened,show (core.num.U32.MAX).val = 4294967295 by decide] at this
      rw [bytes_size]
      omega
    · cases same compact
  peel h with r2 parsed
  cases r2 with
  | Err e =>
    obtain ⟨count,_,rows,_⟩ := LinkObjects.tables ok_
    have there : sectionNames (bytes v.val) < f.sections.size := by rw [count]; exact head.names
    have get := Array.getElem?_eq_getElem there
    have row := rows _ _ get
    have bounded_ := (inside _ (Array.getElem_mem_toList there)).2
    generalize f.sections[sectionNames (bytes v.val)] = s at get row bounded_
    obtain ⟨_,_,kind,_,from_,size,_⟩ := row
    rw [bytes_size] at bounded_
    obtain ⟨ne,bad⟩ := view_err layouts.shdr plain formal start head.names (fun _ three => by
      rw [← kind] at three
      rw [← from_,← size]
      omega) parsed
    refine .sectionNames ne get ?_
    rw [← kind,← from_,← size] at bad
    by_cases three : s.kind = 3
    · refine .inr fun enclosed => ?_
      exact (bad.resolve_left (fun no => no three)) (enclosed_bounded (by omega) enclosed)
    · exact .inl three
  | Ok w =>
    exfalso
    have view := view_ok plain.start plain.count parsed
    dsimp only at h
    peel h with r3 first
    peel h with cf go
    obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      have := aligned_err layouts.ehdr first
      simp at this
      omega
    peel h with eh pick_
    obtain ⟨len,table⟩ := aligned_ok layouts.ehdr first (by decide)
    have ehdr : EhdrOf (field v.val 0 64) eh := by
      have := table.row 0 eh (by simpa using at_ok pick_)
      simpa using this
    have kind : eh.e_type = bald_elf_types.ET_REL := by
      apply UScalar.eq_of_val_eq
      rw [ehdr.kind,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by omega),head.relocatable]
      simp [bald_elf_types.ET_REL]
    have machine : eh.e_machine = 62#u16 := by
      apply UScalar.eq_of_val_eq
      rw [ehdr.machine,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by omega),head.machine]
      simp
    rw [kind,machine] at h
    simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
    replace h := (tested h).resolve_right fun ⟨no,_⟩ => by simp at no
    obtain ⟨_,h⟩ := h
    peel h with o arch
    cases same arch
    dsimp only [core.option.Option.is_none] at h
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by cases yes
    obtain ⟨_,h⟩ := h
    peel h with n count
    peel h with u1 _u1
    peel h with off start_
    peel h with wide cast
    peel h with r4 rows
    peel h with r5 kept
    peel h with cf go
    have count : w.section_headers.len = n := same count
    have start_ : w.section_table_offset = off := same start_
    obtain ⟨secs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by simp at yes
      obtain ⟨_,h⟩ := h
      peel h with nm _nm
      cases same h
    · obtain ⟨_,rfl⟩ := unmapped kept
      have := aligned_err layouts.shdr rows
      rw [← same cast,widened64,← start_,view.start,← count,view.count] at this
      omega

#print axioms headers_refuse

end bald_input_parse

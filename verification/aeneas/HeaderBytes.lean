import HeaderRows

/-! `write_elf_headers` puts the ELF header and the program headers at the start of the file. -/
open Aeneas Aeneas.Std Result
namespace HeaderBytes
open bald_output_program_headers HeaderRows
set_option linter.unusedSimpArgs false

/-- The little-endian bytes of a field. -/
def little (n v : Nat) : List Std.U8 := (List.range n).map fun i => (⟨BitVec.ofNat 8 (v / 256 ^ i)⟩ : Std.U8)

theorem little_length (n v : Nat) : (little n v).length = n := by simp [little]

def ehdrBytes (h : bald_elf_abi.Ehdr) : List Std.U8 :=
  h.e_ident.val ++ little 2 h.e_type.val ++ little 2 h.e_machine.val ++ little 4 h.e_version.val ++ little 8 h.e_entry.val ++
    little 8 h.e_phoff.val ++ little 8 h.e_shoff.val ++ little 4 h.e_flags.val ++ little 2 h.e_ehsize.val ++
    little 2 h.e_phentsize.val ++ little 2 h.e_phnum.val ++ little 2 h.e_shentsize.val ++ little 2 h.e_shnum.val ++
    little 2 h.e_shstrndx.val

def phdrBytes (h : Phdr) : List Std.U8 :=
  little 4 h.p_type.val ++ little 4 h.p_flags.val ++ little 8 h.p_offset.val ++ little 8 h.p_vaddr.val ++
    little 8 h.p_paddr.val ++ little 8 h.p_filesz.val ++ little 8 h.p_memsz.val ++ little 8 h.p_align.val

theorem ehdr_length (h : bald_elf_abi.Ehdr) : (ehdrBytes h).length = 64 := by
  have : h.e_ident.val.length = 16 := by simp
  simp [ehdrBytes,little_length,this]

theorem phdr_length (h : Phdr) : (phdrBytes h).length = 56 := by simp [phdrBytes,little_length]

theorem table_length (rows : List Phdr) : (rows.flatMap phdrBytes).length = 56 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih,phdr_length,List.length_cons]; omega

theorem ehdr_run (h : bald_elf_abi.Ehdr) : ∃ s, ehdr_bytes h = ok s ∧ s.val = ehdrBytes h := by
  have fits : (ehdrBytes h).length ≤ Std.Usize.max := by rw [ehdr_length]; scalar_tac
  refine ⟨.from (ehdrBytes h) fits,?_,by simp⟩
  unfold ehdr_bytes
  exact dite_eq_left fits

theorem phdr_run (rows : Slice Phdr) (small : rows.val.length < 2 ^ 16) :
    ∃ s, phdr_bytes rows = ok s ∧ s.val = rows.val.flatMap phdrBytes := by
  have fits : (rows.val.flatMap phdrBytes).length ≤ Std.Usize.max := by rw [table_length]; scalar_tac
  refine ⟨.from (rows.val.flatMap phdrBytes) fits,?_,by simp⟩
  unfold phdr_bytes
  exact dite_eq_left fits

/-! ## The ELF header -/

theorem narrow16 (x : Std.U64) (h : x.val < 2 ^ 16) :
    ∃ y, U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val :=
  ⟨UScalar.ofNatCore x.val h,by unfold U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from; rw [dite_eq_left h],rfl⟩

/-- The section count and the index of the names, as far as they fit the header. -/
theorem counts (n : Std.U64) (h : n.val < 2 ^ 32) : ∃ a b : Std.U16, encoded_section_counts n = ok (.Ok (a,b)) ∧
    a.val = (if 0xff00 ≤ n.val then 0 else n.val) ∧ b.val = (if 0xff00 ≤ n.val - 1 then 0xffff else n.val - 1) := by
  unfold encoded_section_counts
  by_cases zero : n.val = 0
  · obtain rfl : n = 0#u64 := UScalar.eq_of_val_eq zero
    exact ⟨0#u16,0#u16,by simp,by simp,by simp⟩
  obtain ⟨m,one_,one',vm⟩ := Straight.minus64 n 1#u64 (by scalar_tac)
  have vm : m.val = n.val - 1 := by simpa using vm
  obtain ⟨r,run,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec n)
  obtain ⟨w,is,_⟩ := wide.1 (by scalar_tac)
  subst is
  clear wide
  have low : (core.convert.num.FromU64U16.from bald_elf_types.SHN_LORESERVE).val = 0xff00 := by
    simp [bald_elf_types.SHN_LORESERVE]
  have ne : ¬n = 0#u64 := fun e => zero (by rw [e]; rfl)
  generalize core.convert.num.FromU64U16.from bald_elf_types.SHN_LORESERVE = lo at *
  simp only [ne,ite_false,one_,one',bind_ok,run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift]
  by_cases big : 0xff00 ≤ n.val
  · have big' : n ≥ lo := by change lo.val ≤ n.val; omega
    simp only [big',ite_true]
    by_cases last : 0xff00 ≤ n.val - 1
    · have last' : m ≥ lo := by change lo.val ≤ m.val; omega
      exact ⟨_,_,by simp only [last',ite_true]; rfl,by simp [big],by simp [last,bald_elf_types.SHN_XINDEX]⟩
    · have last' : ¬m ≥ lo := by change ¬lo.val ≤ m.val; omega
      obtain ⟨y,run',vy⟩ := narrow16 m (by omega)
      exact ⟨_,y,by simp only [last',ite_false,run',bind_ok]; rfl,by simp [big],by rw [ite_eq_right last]; omega⟩
  · have big' : ¬n ≥ lo := by change ¬lo.val ≤ n.val; omega
    have last : ¬0xff00 ≤ n.val - 1 := by omega
    have last' : ¬m ≥ lo := by change ¬lo.val ≤ m.val; omega
    obtain ⟨x,run1,vx⟩ := narrow16 n (by omega)
    obtain ⟨y,run2,vy⟩ := narrow16 m (by omega)
    exact ⟨x,y,by simp only [big',ite_false,run1,bind_ok,last',run2],by rw [ite_eq_right big]; omega,by rw [ite_eq_right last]; omega⟩

/-- What the ELF header says about a static image. -/
structure Header (l : ElfHeaderLayout) (shoff shnum : Std.U64) (h : bald_elf_abi.Ehdr) : Prop where
  ident : h.e_ident.val = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8,l.osabi,l.abi_version] ++ List.replicate 7 0#u8
  kind : h.e_type.val = 2
  machine : h.e_machine = l.output_machine
  version : h.e_version.val = 1
  entry : h.e_entry = l.entry_addr
  phoff : h.e_phoff.val = 64
  place : h.e_shoff = shoff
  ehsize : h.e_ehsize.val = 64
  phentsize : h.e_phentsize.val = 56
  phnum : h.e_phnum.val = l.phnum.val
  shentsize : h.e_shentsize.val = 64
  sections : h.e_shnum.val = if 0xff00 ≤ shnum.val then 0 else shnum.val
  names : h.e_shstrndx.val = if 0xff00 ≤ shnum.val - 1 then 0xffff else shnum.val - 1

/-- The first 16 bytes of the file. -/
theorem ident (os abi : Std.U8) : ∃ x : Std.Array Std.U8 16#usize,
    x.val = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8,os,abi] ++ List.replicate 7 0#u8 ∧
    ∀ {β : Type} (f : Std.Array Std.U8 16#usize → Result β),
    Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 16#usize 0#u8) { «end» := 4#usize })
      (uncurry fun s back => Std.bind (lift (Array.to_slice bald_elf_types.ELF_MAGIC)) fun m =>
        Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 s m) fun t =>
        Std.bind (Array.update (back t) 4#usize bald_elf_types.ELFCLASS64) fun a =>
        Std.bind (Array.update a 5#usize bald_elf_types.ELFDATA2LSB) fun b =>
        Std.bind (Array.update b 6#usize bald_elf_types.EV_CURRENT) fun c =>
        Std.bind (Array.update c bald_elf_types.EI_OSABI os) fun d =>
        Std.bind (Array.update d bald_elf_types.EI_ABIVERSION abi) f) = f x := by
  have open_ : ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Std.Array Std.U8 16#usize), core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 16#usize 0#u8) { «end» := 4#usize } = ok (s,back) ∧
      s.val.length = 4 ∧ ∀ t : Slice Std.U8, t.val.length = 4 → (back t).val = t.val ++ List.replicate 12 0#u8 := by
    simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
    intro t size
    match t.val, size with
    | [a,b,c,d], _ => rfl
  obtain ⟨s,back,run,size,keep⟩ := open_
  have magic : (Array.to_slice bald_elf_types.ELF_MAGIC).val = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8] := by
    simp [bald_elf_types.ELF_MAGIC]
  generalize Array.to_slice bald_elf_types.ELF_MAGIC = m at *
  have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s m = ok m := by
    unfold core.slice.Slice.copy_from_slice
    rw [ite_eq_left]
    exact UScalar.eq_of_val_eq (by simp [size,magic])
  have start := keep m (by simp [magic])
  rw [magic] at start
  obtain ⟨x0,at_⟩ : ∃ x0, back m = x0 := ⟨_,rfl⟩
  rw [at_] at start
  have put (x : Std.Array Std.U8 16#usize) (i : Std.Usize) (v : Std.U8) (h : i.val < 16) :
      ∃ y, Array.update x i v = ok y ∧ y.val = x.val.set i.val v := by
    obtain ⟨y,run,is⟩ := Straight.result (Array.update_spec x i v (by simpa using h))
    exact ⟨y,run,by rw [is]; simp⟩
  obtain ⟨x1,r1,v1⟩ := put x0 4#usize bald_elf_types.ELFCLASS64 (by simp)
  obtain ⟨x2,r2,v2⟩ := put x1 5#usize bald_elf_types.ELFDATA2LSB (by simp)
  obtain ⟨x3,r3,v3⟩ := put x2 6#usize bald_elf_types.EV_CURRENT (by simp)
  obtain ⟨x4,r4,v4⟩ := put x3 bald_elf_types.EI_OSABI os (by simp [bald_elf_types.EI_OSABI])
  obtain ⟨x5,r5,v5⟩ := put x4 bald_elf_types.EI_ABIVERSION abi (by simp [bald_elf_types.EI_ABIVERSION])
  refine ⟨x5,?_,fun f => ?_⟩
  · rw [v5,v4,v3,v2,v1,start]
    simp [bald_elf_types.EI_ABIVERSION,bald_elf_types.EI_OSABI,bald_elf_types.EV_CURRENT,bald_elf_types.ELFDATA2LSB,
      bald_elf_types.ELFCLASS64]
  · simp only [run,bind_ok,uncurry_apply_pair,lift,copy,at_,r1,r2,r3,r4,r5]

theorem header {l : ElfHeaderLayout} (st : Static l) (shoff shnum : Std.U64) (some_ : 0 < l.phnum.val) (room : l.phnum.val < 2 ^ 16)
    (sections : 0 < shnum.val ∧ shnum.val < 2 ^ 32) (there : 0 < shoff.val) :
    ∃ h, elf_header l shoff shnum = ok (.Ok h) ∧ Header l shoff shnum h := by
  have size : bald_layout_placement.ehdr_size l.arch = ok 64#u64 := by
    simp [bald_layout_placement.ehdr_size,narrow st]
  have row : bald_layout_placement.phdr_size l.arch = ok 56#u64 := by
    simp [bald_layout_placement.phdr_size,narrow st,bald_layout_placement.PHDR_SIZE]
  have srow : bald_layout_placement.shdr_size l.arch = ok 64#u64 := by
    simp [bald_layout_placement.shdr_size,narrow st,bald_layout_placement.SHDR_SIZE]
  obtain ⟨n,runn,vn⟩ := narrow16 l.phnum room
  obtain ⟨a,b,runc,va,vb⟩ := counts shnum sections.2
  obtain ⟨c64,run64,v64⟩ := narrow16 64#u64 (by decide)
  obtain ⟨c56,run56,v56⟩ := narrow16 56#u64 (by decide)
  have ne : ¬n = 0#u16 := fun e => by rw [e] at vn; simp at vn; omega
  have ns : ¬shnum = 0#u64 := fun e => by rw [e] at sections; simp at sections
  have no : ¬shoff = 0#u64 := fun e => by rw [e] at there; simp at there
  unfold elf_header
  simp only [size,row,srow,bind_ok,runn,runc,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair,ne,ns,no,ite_false,st.fixed.1,Bool.false_eq_true,run64,run56]
  obtain ⟨x,is,run⟩ := ident l.osabi l.abi_version
  refine ⟨⟨x,bald_elf_types.ET_EXEC,l.output_machine,1#u32,l.entry_addr,64#u64,shoff,l.e_flags,c64,c56,n,c64,a,b⟩,?_,
    is,by simp [bald_elf_types.ET_EXEC],rfl,rfl,rfl,rfl,rfl,by simpa using v64,by simpa using v56,vn,by simpa using v64,va,vb⟩
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  exact run fun x => ok (core.result.Result.Ok (⟨x,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ : bald_elf_abi.Ehdr))

/-! ## Writing both tables -/

theorem copied (s t : Slice Std.U8) (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok t := by
  unfold core.slice.Slice.copy_from_slice
  rw [ite_eq_left]
  exact UScalar.eq_of_val_eq (by simpa using h)

/-- The first bytes of a slice, and what comes back when they change. -/
theorem front (out : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ out.val.length) : ∃ s back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out ⟨n⟩ = ok (some s,back) ∧
      s.val = out.val.take n.val ∧ ∀ t : Slice Std.U8, t.val.length = n.val → (back (some t)).val = t.val ++ out.val.drop n.val := by
  have h' : n ≤ out.length := by scalar_tac
  refine ⟨_,_,by simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,h',ite_true]; rfl,by simp [List.slice],?_⟩
  intro t size
  have size' : t.length = n := by scalar_tac
  simp only [size',_root_.dite_true]
  simp [List.setSlice!]
  rw [Nat.min_eq_left (by omega),List.take_length,size]

theorem cut (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) : ∃ a b back,
    core.slice.Slice.split_at_mut s n = ok ((a,b),back) ∧ a.val.length = n.val ∧ b.val.length = s.val.length - n.val ∧
      ∀ x y : Slice Std.U8, x.val.length = n.val → y.val.length = s.val.length - n.val → (back (x,y)).val = x.val ++ y.val := by
  have h' : n ≤ s.length := by scalar_tac
  refine ⟨_,_,_,by unfold core.slice.Slice.split_at_mut; rw [dite_eq_left h'],by simp; omega,by simp,?_⟩
  intro x y hx hy
  simp [hx,hy,h]

theorem put_run (out e p : Slice Std.U8) (room : e.val.length + p.val.length ≤ out.val.length) :
    ∃ v, put out e p = ok (.Ok (),v) ∧ v.val = e.val ++ p.val ++ out.val.drop (e.val.length + p.val.length) := by
  have top := out.property
  have sum : ∃ z, Usize.checked_add (Slice.len e) (Slice.len p) = some z ∧ z.val = e.val.length + p.val.length := by
    have spec := Usize.checked_add_bv_spec (Slice.len e) (Slice.len p)
    cases h : Usize.checked_add (Slice.len e) (Slice.len p) with
    | none => rw [h] at spec; simp at spec; omega
    | some z => rw [h] at spec; exact ⟨z,rfl,by simpa using spec.2.1⟩
  obtain ⟨z,add,vz⟩ := sum
  obtain ⟨s,back,get,vs,keep⟩ := front out z (by omega)
  have ls : s.val.length = z.val := by rw [vs,List.length_take]; omega
  obtain ⟨a,b,join,split_,la,lb,keep'⟩ := cut s (Slice.len e) (by simp; omega)
  have le : (Slice.len e).val = e.val.length := by simp
  have whole := keep' e p le.symm (by omega)
  refine ⟨back (some (join (e,p))),?_,?_⟩
  · unfold put
    simp only [lift,bind_ok,add,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
      get,uncurry_apply_pair,split_,copied a e (by omega),copied b p (by omega)]
  · rw [keep _ (by rw [whole,List.length_append]; omega),whole,vz]

/-- The start of the file holds the ELF header and the table, and the rest stays as it was. -/
theorem wrote {l : ElfHeaderLayout} (st : Static l) (par : bald_par.Par) (out : Slice Std.U8) (shoff shnum : Std.U64)
    (some_ : 0 < l.phnum.val) (room : l.phnum.val < 2 ^ 16) (planned : l.phnum.val = count l + l.spare_program_headers.val)
    (sections : 0 < shnum.val ∧ shnum.val < 2 ^ 32) (there : 0 < shoff.val) (space : 64 + 56 * l.phnum.val ≤ out.val.length) :
    ∃ (v : Slice Std.U8) (h : bald_elf_abi.Ehdr) (rows : List Phdr), write_elf_headers par out l shoff shnum = ok (.Ok (),v) ∧
      v.val = ehdrBytes h ++ rows.flatMap phdrBytes ++ out.val.drop (64 + 56 * l.phnum.val) ∧
      Header l shoff shnum h ∧ Table l rows ∧ rows.length = l.phnum.val := by
  obtain ⟨h,run1,good⟩ := header st shoff shnum some_ room sections there
  obtain ⟨rows,run2,table,size⟩ := headers st room planned
  obtain ⟨a,run3,va⟩ := ehdr_run h
  have de : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨b,run4,vb⟩ := phdr_run (alloc.vec.Vec.deref rows) (by rw [de,size]; exact room)
  rw [de] at vb
  have la : a.val.length = 64 := by rw [va]; exact ehdr_length h
  have lb : b.val.length = 56 * l.phnum.val := by rw [vb,table_length,size]
  obtain ⟨v,run5,vv⟩ := put_run out a b (by omega)
  have big : bald_elf_types.Arch.big_endian l.arch = ok false := by rw [st.arch]; simp [bald_elf_types.Arch.big_endian]
  have len : UScalar.cast .U64 (Slice.len (alloc.vec.Vec.deref rows)) = l.phnum := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    have : (Slice.len (alloc.vec.Vec.deref rows)).val = l.phnum.val := by rw [Slice.len_val]; exact (congrArg List.length de).trans size
    rw [this]
    exact Nat.mod_eq_of_lt l.phnum.hBounds
  refine ⟨v,h,rows.val,?_,by rw [vv,la,lb,va,vb],good,table,size⟩
  unfold write_elf_headers
  simp only [run1,run2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,st.script]
  unfold write_headers
  simp only [lift,bind_ok,len,bne_self_eq_false,Bool.false_eq_true,ite_false,st.fixed.2,narrow st,run3,run4,run5,
    uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,big]

#print axioms wrote
end HeaderBytes

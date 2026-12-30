import OpenedHeaders

/-! `write_elf_headers` for every kind of output of an x86-64 link without a script: the type of the file, and that the claim's reader finds the
rows of the layout. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace UsualFile
open bald_output_program_headers FileParts HeaderRows HeaderBytes HeaderKinds LayoutHeaders OpenedHeaders
open SystemLink (View)
set_option linter.unusedSimpArgs false

variable {l : ElfHeaderLayout}

/-- GNU ld marks a program whose first segment isn't at zero as one that can't move. -/
theorem lowest (rows : Slice Phdr) (at_ : ∃ r ∈ rows.val, r.p_type = bald_elf_types.PT_LOAD ∧ r.p_vaddr = 0#u64) : lowest_load rows = ok (some 0#u64) := by
  unfold lowest_load
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  unfold lowest_load_loop
  have all : ∃ c, loop (fun (x : core.slice.iter.Iter Phdr × Option Std.U64) => lowest_load_loop.body x.1 x.2) (⟨rows,0⟩,none) = ok c ∧ c = some 0#u64 := by
    refine sweep rows (fun (x : core.slice.iter.Iter Phdr × Option Std.U64) => lowest_load_loop.body x.1 x.2) (fun it b => (it,b))
      (fun k b => (∃ r ∈ rows.val.take k, r.p_type = bald_elf_types.PT_LOAD ∧ r.p_vaddr = 0#u64) → b = some 0#u64) (fun c => c = some 0#u64)
      (fun k r b here inv => .inl ?_) (fun b inv => ?_) none (by simp)
    · have next_ : core.slice.iter.IteratorSliceIter.next ⟨rows,k⟩ = ok (some r,⟨rows,k+1⟩) := by
        obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
        simp [core.slice.iter.IteratorSliceIter.next,lt]
        exact is
      have grown : rows.val.take (k+1) = rows.val.take k ++ [r] := by rw [List.take_add_one,here]; rfl
      unfold lowest_load_loop.body
      simp only [next_,bind_ok,uncurry]
      by_cases load : r.p_type = bald_elf_types.PT_LOAD
      · simp only [load,ite_true]
        cases b with
        | none =>
          refine ⟨some r.p_vaddr,by simp [core.option.Option.is_none_or],fun some_ => ?_⟩
          rw [grown] at some_
          obtain ⟨q,mq,ql,qz⟩ := some_
          rcases List.mem_append.mp mq with m | m
          · cases inv ⟨q,m,ql,qz⟩
          · obtain rfl : q = r := by simpa using m
            rw [qz]
        | some v =>
          by_cases less : r.p_vaddr < v
          · refine ⟨some r.p_vaddr,by simp [core.option.Option.is_none_or,lowest_load.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,lowest_load.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,less],fun some_ => ?_⟩
            rw [grown] at some_
            obtain ⟨q,mq,ql,qz⟩ := some_
            rcases List.mem_append.mp mq with m | m
            · cases inv ⟨q,m,ql,qz⟩
              simp at less
            · obtain rfl : q = r := by simpa using m
              rw [qz]
          · refine ⟨some v,by simp [core.option.Option.is_none_or,lowest_load.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,lowest_load.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,less],fun some_ => ?_⟩
            rw [grown] at some_
            obtain ⟨q,mq,ql,qz⟩ := some_
            rcases List.mem_append.mp mq with m | m
            · exact inv ⟨q,m,ql,qz⟩
            · obtain rfl : q = r := by simpa using m
              rw [qz] at less
              congr 1
              apply UScalar.eq_of_val_eq
              scalar_tac
      · refine ⟨b,by simp [load],fun some_ => inv ?_⟩
        rw [grown] at some_
        obtain ⟨q,mq,ql,qz⟩ := some_
        rcases List.mem_append.mp mq with m | m
        · exact ⟨q,m,ql,qz⟩
        · obtain rfl : q = r := by simpa using m
          exact absurd ql load
    · refine ⟨b,?_,inv (by simpa using at_)⟩
      unfold lowest_load_loop.body
      simp [core.slice.iter.IteratorSliceIter.next]
  obtain ⟨c,run,rfl⟩ := all
  exact run

/-- The fields of the ELF header, for a file that can move or not. -/
theorem header (st : Usual l) (shoff shnum : Std.U64) (some_ : 0 < l.phnum.val) (room : l.phnum.val < 2 ^ 16)
    (sections : 0 < shnum.val ∧ shnum.val < 2 ^ 32) (there : 0 < shoff.val) :
    ∃ h, elf_header l shoff shnum = ok (.Ok h) ∧ Header l shoff shnum {h with e_type := bald_elf_types.ET_EXEC} ∧ h.e_type.val = if l.pie then 3 else 2 := by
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
  obtain ⟨x,is,run⟩ := ident l.osabi l.abi_version
  cases moves : l.pie
  all_goals
    unfold elf_header
    simp only [size,row,srow,bind_ok,runn,runc,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair,ne,ns,no,ite_false,ite_true,moves,Bool.false_eq_true,run64,run56]
  · refine ⟨⟨x,bald_elf_types.ET_EXEC,l.output_machine,1#u32,l.entry_addr,64#u64,shoff,l.e_flags,c64,c56,n,c64,a,b⟩,?_,
      ⟨is,by simp [bald_elf_types.ET_EXEC],rfl,rfl,rfl,rfl,rfl,by simpa using v64,by simpa using v56,vn,by simpa using v64,va,vb⟩,by simp [bald_elf_types.ET_EXEC]⟩
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact run fun x => ok (core.result.Result.Ok (⟨x,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ : bald_elf_abi.Ehdr))
  · refine ⟨⟨x,3#u16,l.output_machine,1#u32,l.entry_addr,64#u64,shoff,l.e_flags,c64,c56,n,c64,a,b⟩,?_,
      ⟨is,by simp [bald_elf_types.ET_EXEC],rfl,rfl,rfl,rfl,rfl,by simpa using v64,by simpa using v56,vn,by simpa using v64,va,vb⟩,by simp⟩
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact run fun x => ok (core.result.Result.Ok (⟨x,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ : bald_elf_abi.Ehdr))

/-- **Bald's headers, for every kind of output.** The file starts with them, and the rest stays as it was. The first segment of a program that can move is at zero. -/
theorem written (st : Usual l) (present : Present l) (par : bald_par.Par) (out : Slice Std.U8) (shoff shnum : Std.U64)
    (some_ : 0 < l.phnum.val) (room : l.phnum.val < 2 ^ 16) (planned : l.phnum.val = total l + l.spare_program_headers.val)
    (sections : 0 < shnum.val ∧ shnum.val < 2 ^ 32) (there : 0 < shoff.val) (space : 64 + 56 * l.phnum.val ≤ out.val.length)
    (based : l.gnu_pie_executable = true → ∃ s ∈ l.segments.val, s.vaddr = 0#u64) :
    ∃ (v : Slice Std.U8) (h : bald_elf_abi.Ehdr) (rows : List Phdr), write_elf_headers par out l shoff shnum = ok (.Ok (),v) ∧
      v.val = ehdrBytes h ++ rows.flatMap phdrBytes ++ out.val.drop (64 + 56 * l.phnum.val) ∧
      Header l shoff shnum {h with e_type := bald_elf_types.ET_EXEC} ∧ (h.e_type.val = if l.pie then 3 else 2) ∧ Kinds l rows ∧ rows.length = l.phnum.val := by
  obtain ⟨h,run1,good,kind⟩ := header st shoff shnum some_ room sections there
  obtain ⟨rows,run2,table,size⟩ := usual_headers st present room planned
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
  refine ⟨v,h,rows.val,?_,by rw [vv,la,lb,va,vb],good,kind,table,size⟩
  have low (moves : l.gnu_pie_executable = true) : lowest_load (alloc.vec.Vec.deref rows) = ok (some 0#u64) := by
    refine lowest _ ?_
    rw [de]
    obtain ⟨s,ms,zero⟩ := based moves
    have found : ∃ r ∈ of 1 rows.val, LoadRow l s r := by
      obtain ⟨same,each⟩ := List.forall₂_iff_get.mp table.loads
      obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp ms
      exact ⟨(of 1 rows.val)[n]'(by omega),List.getElem_mem _,each n lt (by omega)⟩
    obtain ⟨r,mr,row⟩ := found
    refine ⟨r,(List.mem_filter.mp mr).1,?_,row.vaddr.trans zero⟩
    apply UScalar.eq_of_val_eq
    rw [row.kind]; simp [bald_elf_types.PT_LOAD]
  unfold write_elf_headers
  simp only [run1,run2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,st.script]
  unfold write_headers
  cases moves : l.gnu_pie_executable
  · simp only [lift,bind_ok,len,bne_self_eq_false,Bool.false_eq_true,ite_false,moves,narrow st,run3,run4,run5,
      uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,big]
  · simp only [lift,bind_ok,len,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,moves,low moves,core.option.Option.is_some_and,
      write_headers.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,write_headers.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,narrow st,run3,run4,run5,
      uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,big]

/-- **What the claim's reader finds in the finished file**, if later writers leave the headers alone: the rows of the table, the type of the file, the entry address
and the place of the section headers. -/
theorem read_back {h : bald_elf_abi.Ehdr} {rows : List Phdr} {shoff shnum : Std.U64} {b : ByteArray} (machine : l.output_machine.val = 62)
    (good : Header l shoff shnum {h with e_type := bald_elf_types.ET_EXEC}) (kind : h.e_type.val = if l.pie then 3 else 2) (size : rows.length = l.phnum.val)
    (still : HeaderRead.At b 0 (ehdrBytes h ++ rows.flatMap phdrBytes)) (room : 64 + 56 * l.phnum.val ≤ b.size) :
    ((b.size ≥ 64 ∧ (∀ i < 7, Relr.Elf.bytes b i = [0x7f,0x45,0x4c,0x46,2,1,1][i]!) ∧ Relr.Elf.number b 18 2 = 62 ∧ Relr.Elf.number b 54 2 = 56) ∧
      Relr.Elf.number b 32 8+56*Relr.Elf.number b 56 2 ≤ b.size ∧ ((View.programs b).map fun h => (View.mapped h,h.flags,h.align)) = rows.map shown) ∧
    (Relr.Elf.number b 16 2 = if l.pie then 3 else 2) ∧ Relr.Elf.number b 24 8 = l.entry_addr.val ∧ Relr.Elf.number b 40 8 = shoff.val := by
  obtain ⟨-,read⟩ := HeaderRead.read_header still.append.1
  have id_ : h.e_ident.val = _ := good.ident
  have machine_ : h.e_machine = l.output_machine := good.machine
  have entry : h.e_entry = l.entry_addr := good.entry
  have place : h.e_shoff = shoff := good.place
  exact ⟨found ⟨still,by rw [size]; exact room,by rw [id_]; rfl,by rw [machine_]; exact machine,good.phoff,good.phentsize,good.phnum.trans size.symm⟩,
    read.kind.trans kind,read.entry.trans (by rw [entry]),read.shoff.trans (by rw [place])⟩

#print axioms written
#print axioms read_back
end UsualFile

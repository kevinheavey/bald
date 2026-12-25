import BaldStage
import LinkStaticRelocations

/-! `Reads` as a check that the kernel can run, for the objects of an example. -/
open Aeneas Aeneas.Std Result
namespace ReadsCheck
open bald_output_apply_types BaldStage LinkObjects LinkReference
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo readInfoAs sectionNames nameAt)
variable {σ : Type} [Foreign σ]

def shdr (h : bald_elf_abi.Shdr) : List Nat := [h.sh_type.val,h.sh_flags.val,h.sh_offset.val,h.sh_size.val,h.sh_link.val,h.sh_info.val,h.sh_entsize.val]
def row (s : Relr.Elf.Objects.Section) : List Nat := [s.kind,s.flags,s.start,s.size,s.link,s.info,s.stride]

/-- The `i`-th header has the alignment and the name that the file gives. -/
def titled (u : Parsed σ) (b : ByteArray) (f : FileInfo) (i : Nat) (h : bald_elf_abi.Shdr) : Bool :=
  h.sh_addralign.val == number b (number b 40 8 + 64*i + 48) 8 &&
    match f.sections[sectionNames b]? with
    | none => true
    | some t => match nameAt b t (number b (number b 40 8 + 64*i) 4) with
      | .error _ => true
      | .ok n => text u.file.shstrtab h.sh_name.val == n

/-- The `i`-th symbols agree. -/
def alike (u : Parsed σ) (x : bald_elf_abi.Sym) (s : Relr.Elf.Objects.Symbol) : Bool :=
  text u.file.strtab x.st_name.val == s.name && x.st_info.val == s.info && x.st_other.val == s.other && x.st_value.val == s.value && x.st_size.val == s.size &&
    x.st_shndx.val != 0xffff && index x x.st_shndx.val == if s.sect = LinkIndex.inputLargeCommon then LinkIndex.inputCommon else s.sect

/-- The number of the section stands in the symbol itself. -/
theorem sect {u : bald_input_types.ObjectFile (σ := σ)} {n : Std.Usize} {x : bald_elf_abi.Sym} (at_ : u.symbols.val[n.val]? = some x) (plain : x.st_shndx.val ≠ 0xffff) :
    ∃ k, u.sym_shndx n = .ok k ∧ k.val = x.st_shndx.val := by
  have run : u.symbols.index_usize n = ok x := by simp [Slice.index_usize,at_]
  have small : x.st_shndx.val < 2^16 := by scalar_tac
  unfold bald_input_types.ObjectFile.sym_shndx
  rw [run]
  have other : ¬(x.st_shndx = bald_elf_types.SHN_XINDEX) := fun h => plain (by rw [h]; simp [bald_elf_types.SHN_XINDEX])
  refine ⟨UScalar.cast .U32 x.st_shndx,(bind_tc_ok ..).trans (ite_eq_right other),?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

/-- No section has relocations. -/
def bare (f : FileInfo) : Bool := (f.sections.toList.all fun t => !StaticRelocations.encoded t) &&
  f.sections.toList.all fun s => (rowOffsets f s).isEmpty

def agree (u : Parsed σ) (b : ByteArray) (f : FileInfo) : Bool :=
  u.file.sections.val.map shdr == f.sections.toList.map row && u.file.sections.val.zipIdx.all (fun (h,i) => titled u b f i h) &&
    u.file.symbols.val.length == f.symbols.size && (u.file.symbols.val.zip f.symbols.toList).zipIdx.all (fun ((x,s),_) => alike u x s) &&
    f.symbols.toList.zipIdx.all (fun (s,i) => (s.binding == 0) == decide (i < u.file.first_global.val)) && bare f

theorem zipped {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) : (x,i) ∈ xs.zipIdx := by
  rw [List.mem_iff_getElem?]; exact ⟨i,by simp [List.getElem?_zipIdx,h]⟩

theorem reads {u : Parsed σ} {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) (same : bytesOf u.file.data = b) (none_ : ∀ i, u.rows i = [])
    (ok : agree u b f = true) : Reads u b f := by
  simp only [agree,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨sections,titles⟩,count⟩,symbols⟩,globals⟩,bare_⟩ := ok
  refine { read, bytes := same, sections := ?_, headers := fun i h at_ => ?_, symbols := ⟨count,fun i x s at_ there => ?_⟩, globals := fun _ i s at_ => ?_,
           relocations := fun c g ran_ s ms _ _ => ?_ }
  · have pair : List.Forall₂ (fun h s => shdr h = row s) u.file.sections.val f.sections.toList := by
      rw [← List.forall₂_map_left_iff (f := shdr) (R := fun x s => x = row s),← List.forall₂_map_right_iff (f := row) (R := Eq),List.forall₂_eq_eq_eq]
      exact sections
    refine pair.imp fun h s eq => ?_
    simp only [shdr,row,List.cons.injEq,and_true] at eq
    exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.1,eq.2.2.2.2.2.2⟩
  · have h := List.all_eq_true.mp titles _ (zipped at_)
    simp only [titled,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨fun a is _ => h.1.trans is.symm,fun t there _ n called => ?_⟩
    have h := h.2
    rw [there] at h
    dsimp only at h
    rw [called] at h
    exact beq_iff_eq.mp h
  · have h := List.all_eq_true.mp symbols ((x,s),i) (zipped (by rw [List.getElem?_zip_eq_some]; exact ⟨at_,by simpa using there⟩))
    simp only [alike,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,plain⟩,here⟩ := h
    refine ⟨a,?_,b,c,d,e⟩
    have few := (List.getElem?_eq_some_iff.mp at_).1
    have n_ : (Usize.ofNatCore i (by scalar_tac)).val = i := UScalar.ofNatCore_val_eq _
    obtain ⟨k,run,is⟩ := ReadsCheck.sect (u := u.file) (n := Usize.ofNatCore i (by scalar_tac)) (by rw [n_]; exact at_) (by simpa using plain)
    exact ⟨_,k,n_,run,by rw [is]; exact here⟩
  · have h := List.all_eq_true.mp globals (s,i) (zipped (by simpa using at_))
    simpa using Bool.eq_iff_iff.mp (beq_iff_eq.mp h)
  · simp only [bare,Bool.and_eq_true] at bare_
    have empty : (f.sections.toList.filter StaticRelocations.encoded).isEmpty = true := by
      rw [List.isEmpty_iff,List.filter_eq_nil_iff]
      intro t mt
      simpa using List.all_eq_true.mp bare_.1 t mt
    unfold StaticRelocations.expand at ran_
    simp only [empty,ite_true] at ran_
    cases ran_
    rw [none_,List.isEmpty_iff.mp (List.all_eq_true.mp bare_.2 s ms)]
    exact .nil

#print axioms reads
end ReadsCheck

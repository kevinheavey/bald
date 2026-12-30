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

/-- Each loaded section has the rows of its tables. -/
def patched (u : Parsed σ) (b : ByteArray) (f : FileInfo) : Bool := f.sections.toList.all fun s =>
  s.flags &&& 2 == 0 || s.flags &&& 0x800 != 0 || match Edited.rowsFor b f s with
    | some rs => (u.rows s.index).map record == rs
    | none => true

def agree (u : Parsed σ) (b : ByteArray) (f : FileInfo) : Bool :=
  u.file.sections.val.map shdr == f.sections.toList.map row && u.file.sections.val.zipIdx.all (fun (h,i) => titled u b f i h) &&
    u.file.symbols.val.length == f.symbols.size && (u.file.symbols.val.zip f.symbols.toList).zipIdx.all (fun ((x,s),_) => alike u x s) &&
    f.symbols.toList.zipIdx.all (fun (s,i) => (s.binding == 0) == decide (i < u.file.first_global.val)) && patched u b f

theorem zipped {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) : (x,i) ∈ xs.zipIdx := by
  rw [List.mem_iff_getElem?]; exact ⟨i,by simp [List.getElem?_zipIdx,h]⟩

theorem reads {u : Parsed σ} {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) (same : bytesOf u.file.data = b)
    (ok : agree u b f = true) : Reads u b f := by
  simp only [agree,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨sections,titles⟩,count⟩,symbols⟩,globals⟩,rows_⟩ := ok
  refine { read, bytes := same, sections := ?_, headers := fun i h at_ => ?_, symbols := ⟨count,fun i x s at_ there => ?_⟩, globals := fun _ i s at_ => ?_,
           relocations := fun s ms loaded plain rs rows => ?_ }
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
  · have h := List.all_eq_true.mp rows_ s ms
    rw [rows] at h
    simpa [loaded,plain] using h

/-- One entry for each global name. -/
def metas (look : Lookup) (u : Parsed σ) (f : FileInfo) : Bool :=
  u.file.gsym_meta.val.map (fun m => [m.len.val,m.c.val,m.h.val % 16]) ==
    (f.symbols.toList.drop u.file.first_global.val).map fun s => [s.name.length,look.hash s.name,look.route s.name]

/-- The name that signs a group, if one does. -/
def signer (b : ByteArray) (f : FileInfo) (sym : Relr.Elf.Objects.Symbol) : Option (List Nat) :=
  if !sym.name.isEmpty then some sym.name else do
    (nameAt b (← f.sections[sectionNames b]?) (number b (number b 40 8 + 64*(← f.sections[sym.sect]?).index) 4)).toOption

theorem signer_of {b : ByteArray} {f : FileInfo} {sym n} (h : Signs b f sym n) : signer b f sym = some n := by
  unfold signer
  rcases h with ⟨some_,rfl⟩ | ⟨none_,_,place,names,_,read⟩
  · rw [ite_eq_left (by simpa using some_)]
  · simp [none_,place,names,read,Except.toOption]

/-- Each group has the flag and members of its section, and the hash of its signature. -/
def grouped (look : Lookup) (b : ByteArray) (f : FileInfo) (g : bald_input_types.ComdatGroup) (s : Relr.Elf.Objects.Section) : Bool :=
  g.comdat == (number b s.start 4 % 2 == 1) &&
    g.members.val.map (fun m => (show Std.U32 from m).val) == ((List.range (s.size/4 - 1)).map fun j => number b (s.start+4+j*4) 4) &&
    match f.symbols[s.info]? with
    | none => true
    | some sym => match signer b f sym with
      | none => true
      | some n => g.confirm.val == look.hash n && g.sig_len.val == n.length && g.shard.val == look.route n

/-- Shard `sh` lists its groups in order. -/
def shard (u : Parsed σ) (sh : Nat) : Bool :=
  match u.file.comdat_offsets.val[sh]?, u.file.comdat_offsets.val[sh+1]? with
  | some start, some stop => decide (start.val ≤ stop.val) && decide (stop.val ≤ u.file.comdat_order.val.length) &&
      ((u.file.comdat_order.val.take stop.val).drop start.val).map (fun g => (show Std.U32 from g).val) ==
        (List.range u.file.comdat_groups.val.length).filter fun k => (u.file.comdat_groups.val[k]?).any fun g => g.shard.val == sh
  | _, _ => false

def tabled (look : Lookup) (u : Parsed σ) (b : ByteArray) (f : FileInfo) : Bool :=
  let gs := f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)
  metas look u f && u.file.comdat_groups.val.length == gs.length && (u.file.comdat_groups.val.zip gs).all (fun (g,s) => grouped look b f g s) &&
    (List.range 16).all (shard u)

private theorem pairs {α β : Type} {xs : List α} {ys : List β} {p : α × β → Bool} (len : xs.length = ys.length) (all : (xs.zip ys).all p = true) :
    List.Forall₂ (fun x y => p (x,y) = true) xs ys := by
  rw [List.forall₂_iff_zip]
  exact ⟨len,fun mem => List.all_eq_true.mp all _ mem⟩

/-- `Indexed` as a check. -/
theorem indexed {look : Lookup} {u : Parsed σ} {b : ByteArray} {f : FileInfo} (few : ∀ n, look.route n < 16)
    (ok : tabled look u b f = true) : Indexed look u b f := by
  simp only [tabled,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨names,count⟩,groups⟩,shards⟩ := ok
  refine ⟨few,?_,(pairs (beq_iff_eq.mp count) groups).imp fun g s h => ?_,fun sh lt => ?_⟩
  · have pair := beq_iff_eq.mp names
    rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff] at pair
    refine pair.imp fun m s eq => ?_
    simp only [List.cons.injEq,and_true] at eq
    exact eq
  · simp only [grouped,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨h.1.1,h.1.2,fun _ sym n at_ name_ => ?_⟩
    have h := h.2
    rw [at_] at h
    dsimp only at h
    rw [signer_of name_] at h
    simpa [and_assoc] using h
  · have h := List.all_eq_true.mp shards sh (List.mem_range.mpr lt)
    unfold shard at h
    split at h
    · rename_i start stop a b
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      exact ⟨start,stop,a,b,h.1.1,h.1.2,h.2⟩
    · cases h

#print axioms reads
#print axioms indexed
end ReadsCheck

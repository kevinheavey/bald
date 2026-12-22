import LinkDefiningRows

/-! The winning ELF slot is read in the selected file table.
Its symbol index is absolute, including locals, while its file
number is compact and may differ from the archive position. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkLayout LinkResolve
open Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects Direct.bald_input_types
open LinkReference.Dispatch.Sizes
namespace LinkReference.Defining
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

def direct (id : SourceId.InputSymbolId) : InputSymbolId := ⟨id.file,id.sym⟩

def originId (r : Request) (j : Job) (d : Defn) : Result SourceId.InputSymbolId :=
  match Winning.locate r d with
  | none => fail .panic
  | some x => sourceId j x.file x.index

variable {r : Request} {j : Job} {k : Nat} {d : Defn} {x : Winning.Row}
    {seed : ObjectFile} {fs : Slice ObjectFile}

theorem located (hit : Winning.locate r d = some x) :
    x.file = d.sectionId / LinkIndex.stride ∧ ∃ ms, r.members = .ok ms ∧
      (r.regular ++ ms)[x.file]? = some x.bytes ∧ readInfoAs 8 1 x.bytes = .ok x.obj := by
  cases archive : r.members with
  | error => simp [Winning.locate,archive,Except.toOption] at hit
  | ok ms =>
    cases atFile : (r.regular ++ ms)[d.sectionId / LinkIndex.stride]? with
    | none => simp [Winning.locate,archive,Except.toOption,atFile] at hit
    | some b =>
      cases read : readInfoAs 8 1 b with
      | error => simp [Winning.locate,archive,Except.toOption,atFile,read] at hit
      | ok f =>
        simp [Winning.locate,archive,Except.toOption,atFile,read] at hit
        obtain ⟨i,_,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases Option.some.inj eq
        exact ⟨rfl,ms,rfl,atFile,read⟩

/-- Recover the resolved section and the actual ELF field separately.
SIZE works for every decoded row. Only eager assignment requires the
direct-index bound, under which SHN_XINDEX cannot occur. -/
def FileEntry (r : Request) (obj : ObjectFile) (id : InputSymbolId) (size : Std.U64) (sec : Nat) :=
  ∃ s, obj.symbols.val[(index id.sym).val]? = some s ∧ s.st_size = size ∧
    (Binding.Direct r → IndexField sec s.st_shndx.val ∧ s.st_shndx.val < 65535)

theorem FileEntry.size {obj : ObjectFile} {id : InputSymbolId} {z : Std.U64} {n : Nat}
    (h : FileEntry r obj id z n) : Entry obj id z := by
  obtain ⟨s,atRow,size,_⟩ := h
  exact ⟨s,atRow,size⟩

theorem size_entry {sec : Nat} {sym : Binding.Sym} {word : Binding.Bytes}
    (input : GlobalValue.Input x sym word) (field : IndexField sec sym.shndx.val)
    (short : Binding.Direct r → sym.shndx.val < 65535) (file : Std.U32) :
    FileEntry r (projectFile seed x.bytes x.obj) ⟨file,Keys.narrow x.index⟩ sym.size sec := by
  refine ⟨toSymbol (LocalValue.symbol sym),?_,rfl,?_⟩
  · simp only [projectFile,Slice.from_val,index,Keys.wide,Keys.narrow_val input.narrow,
      List.getElem?_map,LocalValue.loaded input.read input.valid,Option.map_some]
  · intro direct
    have bound := short direct
    have eq : (toSymbol (LocalValue.symbol sym)).st_shndx.val = sym.shndx.val := by
      simp [toSymbol,LocalValue.symbol]; omega
    rw [eq]
    exact ⟨field,bound⟩

/-- The eager walk may inspect a definition that is never relocated.
Its file and symbol must still be in bounds. -/
theorem Loaded.winner (h : Loaded seed r j fs) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) (fits : FitsFiles j)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ id file, originId r j d = ok id ∧ (files j)[id.file.val]? = some (d.sectionId / LinkIndex.stride) ∧
      fs.val[id.file.val]? = some file ∧
      FileEntry r file (direct id) (scalar d.size) (d.sectionId % LinkIndex.stride) := by
  obtain ⟨ms,idx,b,f,i,t,archive,slot,read,hit,row,small,same,kind,_,allocated⟩ :=
    Winning.fileRow ready win raw
  have limit := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,slot⟩)
  obtain ⟨sym,_,input,fields⟩ := GlobalValue.decode idx limit read row small kind
  have atFile : idx = d.sectionId / LinkIndex.stride := (located hit).1
  have selected : idx ∈ files j := by rw [atFile]; exact winner_file ready win raw
  obtain ⟨make,_,pos,_⟩ := identify fits selected small
  refine ⟨idOf j idx i,_,?_,?_,h.entry _ _ _ _ _ pos archive slot read,?_⟩
  · rw [originId,hit]; exact make
  · rw [← atFile]; exact pos
  · have size : sym.size.val = d.size := fields.size.trans (congrArg Defn.size same)
    have eq : (scalar d.size : Std.U64) = sym.size := by
      apply UScalar.eq_of_val_eq
      rw [← size]; exact Batch.scalar64 sym.size.bv.isLt
    have inside : t.sect < LinkIndex.stride := by
      rcases allocated with abs | ⟨_,pos,_⟩
      · rw [abs]; decide
      · have := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose (tables read).2.1
        unfold LinkIndex.stride
        omega
    have sec : d.sectionId % LinkIndex.stride = t.sect := by
      rw [← same]; exact (LinkIndex.split inside).2
    rw [eq,sec]
    apply size_entry input fields.sect
    intro direct
    rcases allocated with abs | ⟨_,pos,_⟩
    · rw [fields.sect.absolute abs]; decide
    · have narrow := direct ms archive b (List.mem_iff_getElem?.mpr ⟨idx,slot⟩) f read
      have small := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose narrow
      rw [fields.sect.direct small]; omega

end LinkReference.Defining

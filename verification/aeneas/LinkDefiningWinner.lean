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
    x.file = d.sectionId / 65536 ∧ ∃ ms, r.members = .ok ms ∧
      (r.regular ++ ms)[x.file]? = some x.bytes ∧ readInfoAs 8 1 x.bytes = .ok x.obj := by
  cases archive : r.members with
  | error => simp [Winning.locate,archive,Except.toOption] at hit
  | ok ms =>
    cases atFile : (r.regular ++ ms)[d.sectionId / 65536]? with
    | none => simp [Winning.locate,archive,Except.toOption,atFile] at hit
    | some b =>
      cases read : readInfoAs 8 1 b with
      | error => simp [Winning.locate,archive,Except.toOption,atFile,read] at hit
      | ok f =>
        simp [Winning.locate,archive,Except.toOption,atFile,read] at hit
        obtain ⟨i,_,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases Option.some.inj eq
        exact ⟨rfl,ms,rfl,atFile,read⟩

theorem size_entry {sym : Binding.Sym} {word : Binding.Bytes}
    (input : GlobalValue.Input x sym word) (file : Std.U32) :
    Entry (projectFile seed x.bytes x.obj) ⟨file,Keys.narrow x.index⟩ sym.size := by
  refine ⟨toSymbol (LocalValue.symbol sym),?_,rfl⟩
  simp only [projectFile,Slice.from_val,index,Keys.wide,Keys.narrow_val input.narrow,
    List.getElem?_map,LocalValue.loaded input.read input.valid,Option.map_some]

theorem Loaded.winner (h : Loaded seed r j fs) {l : Layout} {out : ByteArray} {a : Site}
    (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ id file, originId r j d = ok id ∧ (files j)[id.file.val]? = some (d.sectionId / 65536) ∧
      fs.val[id.file.val]? = some file ∧ Entry file (direct id) (scalar d.size) := by
  obtain ⟨row,sym,word,hit,input,size,_⟩ := GlobalValue.recovered ready image host live named win raw
  obtain ⟨atFile,ms,archive,slot,read⟩ := located hit
  have selected : row.file ∈ files j := by rw [atFile]; exact winner_file ready win raw
  obtain ⟨make,_,pos,_⟩ := identify fits selected input.narrow
  refine ⟨idOf j row.file row.index,_,?_,?_,h.entry _ _ _ _ _ pos archive slot read,?_⟩
  · rw [originId,hit]; exact make
  · rw [← atFile]; exact pos
  · have eq : (scalar d.size : Std.U64) = sym.size := by
      apply UScalar.eq_of_val_eq
      rw [← size]; exact Batch.scalar64 sym.size.bv.isLt
    rw [eq]
    exact size_entry input _

end LinkReference.Defining

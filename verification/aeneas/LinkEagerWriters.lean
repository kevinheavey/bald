import LinkEagerInput
import LinkDefiningOutputs

/-! Both the SIZE reader and the address loop now take their
definitions, file-global IDs and physical input symbols from one
resolution. All sections of the fresh image share this context. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkRepair.Extracted Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Defining LinkReference.Binding
open _root_.Slots
namespace LinkReference.Eager
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384

theorem Complete.supplies {wide c pos s x} (h : Complete wide c pos s x)
    (first : Bool) (obj : MergeFile) : SuppliesValues s (table wide c pos s x first obj) := by
  intro _ n t hit _
  exact ⟨h.input first obj hit,rfl⟩

def WritesWith (inputs : Nat → ByteArray → FileInfo → LocalValue.Input)
    (choose : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray)
    (seed : InputFile) (fs : Slice InputFile) (res : NativeTable) (b : Slots.Base)
    (c : FileSymbolContext) :=
  ∃ ms, r.members = .ok ms ∧
    ∀ p ∈ j.parts, (p.zeroFill ∧ ZeroStorage l out p) ∨
      ∃ idx bytes f sec, Origin (r.regular ++ ms) p idx bytes f sec ∧
        p.zeroFill = false ∧ LinkArrays.initialized sec.kind ∧
        ∃ (size : bytes.size ≤ Std.Usize.max) (fits : sec.size ≤ Std.Usize.max),
          ∀ g, ∃ s : Symbols, SameRows s (collect choose j l g idx bytes f) ∧
            res.file_globals.val[(fileId j idx).val]? = some s.row ∧
            Source c (fileId j idx) (file b.file (projectFile seed bytes f)) s ∧
            Complete b.wide c (fileId j idx) s (inputs idx bytes f) ∧
            ∃ dst : Buffer, dst.val.length = p.size ∧
              (contents dst).map some = memory out (atId l p.block.id).address p.size ∧
              runRows (.repair s) l p.block.id sec idx bytes f size
                (rowOffsets f sec) (Batch.copied bytes f sec fits) = ok (some dst) ∧
              ∀ flags, StaticFlags res flags → ∀ ambient first obj,
                runRows (.fresh (applyInput ambient fs res flags j idx sec)
                    (table b.wide c (fileId j idx) s (inputs idx bytes f) first obj))
                  l p.block.id sec idx bytes f size
                  (rowOffsets f sec) (Batch.copied bytes f sec fits) = ok (some dst)

def Writes (choose : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray)
    (seed : InputFile) (fs : Slice InputFile) (res : NativeTable) (b : Slots.Base)
    (c : FileSymbolContext) :=
  WritesWith (LocalValue.input j l) choose r j l out seed fs res b c

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {fs : Slice InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable} {seed : InputFile}
    {choose : SelectorFn} {b : Slots.Base} {place : Placements} {c : FileSymbolContext}
    {ss : List Keys.Shard} {route : Router}

theorem Tables.writes (h : Tables b place fs res ps choose r j l addr c)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (fits : FitsFiles j) (loaded : Loaded seed r j fs)
    (null : ∀ g, choose j l g none false = ok (.resolved Binding.nullTarget))
    (values : Supplies ps ss route choose r j l addr)
    (runs : Defining.Writes ss route choose r j l out fs res) :
    Writes choose r j l out seed fs res b c := by
  obtain ⟨ms,archive,parts⟩ := runs
  refine ⟨ms,archive,?_⟩
  intro p mem
  rcases parts p mem with zero | ⟨idx,bytes,f,sec,src,data,kind,size,room,write⟩
  · exact .inl zero
  refine .inr ⟨idx,bytes,f,sec,src,data,kind,size,room,?_⟩
  have pos : (Defining.files j)[(fileId j idx).val]? = some idx :=
    (identify (index := 0) fits (active_part ready mem src) (by decide)).2.2.1
  have atFile := loaded.entry _ _ _ _ _ pos archive src.1 src.2.1
  obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  intro g
  obtain ⟨s,same,ids,read,dst,len,bytesEq,repair,fresh⟩ := write g
  have source := h.source src.2.1 parsed size atFile same ids
  have locals := LocalValue.agrees ready image src.2.1 size (declarations parsed)
    same (null g) source.shape b.wide
  have full := h.complete source (values _ archive _ mem data _ _ _ _ src _ _ read)
    (locals.fill source.shape)
  exact ⟨s,same,ids,source,full,dst,len,bytesEq,repair,
    fun _ static ambient first obj => fresh _ static ambient _ (full.supplies first obj)⟩

end LinkReference.Eager

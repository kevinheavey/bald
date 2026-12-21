import LinkDefiningView

/-! Size is read from the selected file's symbol, the merged
COMMON payload, or the zero-size branch of the Rust reader.
The use-site object and the defining object can be different. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Extracted.Reader LinkReference.Dispatch LinkReference.Dispatch.Sizes
open Direct.bald_input_types Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3400000
set_option maxRecDepth 16384

def selectedSize : Option Defn → Std.U64
  | some d => scalar d.size
  | none => 0#u64

variable {r : Request} {j : Job} {k : Nat} {l : Layout} {out : ByteArray} {a : Site}
    {seed : ObjectFile} {fs : Slice ObjectFile}
    {o : Option Defn} {v : Definition} {rank : Std.U8}
    {res : Direct.bald_resolve_types.Resolution} {gi : GlobalId}

theorem View.size (h : View r j k o v rank) (win : lookup j.source.input k = o)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j) (table : Loaded seed r j fs)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (empty : res.discarded_dynamic_sizes.size = 0) :
    @Winner queries fs res gi v (selectedSize o) := by
  let _ := queries
  cases h with
  | missing =>
    apply Winner.weak
    change (if res.discarded_dynamic_sizes.size = 0 then ok none else fail .panic) = _
    rw [ite_eq_left empty]
  | common => exact .common _ _
  | regular d source =>
    rcases source with ⟨synthetic,zero⟩ | physical
    · simp only [definition,symbol,synthetic,ite_true,selectedSize,zero]
      exact .linker
    obtain ⟨id,file,make,_,found,entry⟩ := table.winner ready image host fits live named win physical
    obtain ⟨eq,nz⟩ := physical_symbol ready image fits live named win physical make
    rw [eq,definition,ite_eq_right (show (toBinding id).sym ≠ 0#u32 from nz)]
    have copied : fs.val[(index (direct id).file).val]? = some file := by
      rw [Keys.wide]; exact found
    exact .defined copied entry

variable {obj : ObjectFile} {id : InputSymbolId} {g : Global} {addr : Batch.NameAddress}
    {word : Binding.Bytes} {ds : Direct.bald_layout_placement.Deletions}

theorem Chosen.size (h : Chosen r j addr word g)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j) (table : Loaded seed r j fs)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (spelling : key (Batch.spellingOf word) = k)
    (input : Row obj res id gi g) (empty : res.discarded_dynamic_sizes.size = 0)
    (aliases : res.defsym_aliases.val = []) (kept : ds.map.size = 0) :
    @Direct.bald_reloc.symbol_size queries fs obj res id (some ds) =
      ok (selectedSize (lookup j.source.input k)) := by
  have view := h.winner
  rw [spelling] at view
  let _ := queries
  exact globalSize input (view.size rfl ready image host fits table live named empty) kept aliases

end LinkReference.Defining

import LinkDefiningUse

/-! Prepare a single shared resolution and input file table. The
translated SIZE lookup can use the physical symbol number of any
active nonlocal occurrence of a name needed at a live site. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve LinkLayout LinkPlan
open LinkReference.Batch LinkReference.Dispatch
open Direct.bald_input_types Direct.bald_resolve_types Direct.bald_layout_placement
namespace LinkReference.Defining
set_option maxHeartbeats 3700000
set_option maxRecDepth 16384

def setup (lld : Bool) (r : Request) (j : Job) (addr : NameAddress) (ps : List NamePart)
    (ss : List Keys.Shard) (route : Router) (seed : ObjectFile) (base : NativeTable) :
    Result (Slice ObjectFile × NativeTable) := do
  let fs ← fileTable seed r j
  let gs ← globals lld r j addr ps
  let ids ← vectors ss route r j
  ok (fs,install base gs ids)

def ReadsSize (r : Request) (j : Job) (addr : NameAddress) (fs : Slice ObjectFile)
    (res : NativeTable) (x : InputRow) (gi : GlobalId) :=
  ∃ id obj word g, Use r j addr fs res x gi id obj word g ∧
    ∀ a ∈ sites j.source (oracle j.source.input), a.key = some (key x.spelling.bytes) →
      ∀ ds : Deletions, ds.map.size = 0 →
        @Direct.bald_reloc.symbol_size queries fs obj res (direct id) (some ds) =
          ok (selectedSize (lookup j.source.input (key x.spelling.bytes)))

structure Reader (lld : Bool) (r : Request) (j : Job) (addr : NameAddress) (ps : List NamePart)
    (ss : List Keys.Shard) (route : Router) (total : Std.U32) (seed : ObjectFile) (base : NativeTable)
    (fs : Slice ObjectFile) (res : NativeTable) : Prop where
  run : setup lld r j addr ps ss route seed base = ok (fs,res)
  files : Loaded seed r j fs
  slots : Indexed ss route r j res.file_globals.slice
  bindings : Resolved lld r j addr ps total res.globals.slice
  empty : res.discarded_dynamic_sizes.size = 0
  aliases : res.defsym_aliases.val = []
  use : ∀ x ∈ activeRows r j, ReadsSize r j addr fs res x (Keys.idFor ss (route x.spelling.bytes))

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {packed : List PackedFile} {ps : List NamePart} {lld : Bool} {l : Layout} {out : ByteArray}

theorem reader (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j)
    (parts : NameParts d n r j flags packed ss bs t ps) (dir : Batch.Directory ss d n r j total bs t)
    (plain : lld → ∀ k, OrdinaryName j k) (addr : NameAddress) (seed : ObjectFile) (base : NativeTable) :
    ∃ fs res, Reader lld r j addr ps ss (d.route n) total seed base fs res := by
  obtain ⟨fs,table⟩ := loaded ready fits seed
  obtain ⟨gs,bound⟩ := resolved ready image.2.resolved host parts dir addr plain
  obtain ⟨ids,rows⟩ := indexed ready fits ss (d.route n)
  refine ⟨fs,install base gs ids,?_,table,rows,bound,rfl,rfl,?_⟩
  · rw [setup,table.run,bind_ok,bound.run,bind_ok,rows.run,bind_ok]
  intro x mem
  obtain ⟨id,obj,word,g,hit⟩ := bound.use fits ready host parts dir table rows base mem
  refine ⟨id,obj,word,g,hit,?_⟩
  intro a live named ds kept
  exact hit.chosen.size ready image host fits table live named (congrArg key hit.spelling)
    hit.row rfl rfl kept

end LinkReference.Defining

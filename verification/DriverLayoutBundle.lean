import DriverRetainRoots
import DriverEntrySymbol
import DriverHeaderLoads

/-! One fixed executable, from the surviving pieces through the last entry stores.
The header table used for room placement must be the one read back from the file. -/
namespace LinkReference.Equivalence.DriverLayoutBundle
open SystemLink SystemLink.Meaning SystemLink.Stages LinkRoutes
open Relr.Dynamic.Place DriverHeaderLoads

/-- Input order and coverage needed for linker-defined ranges and GCC tables.
Extra rows are allowed for sections outside the ordinary pieces. -/
structure Ranges (c : Case) (keep : Section → Bool) (l : LayoutResult)
    (more : List (Nat × Nat)) : Prop where
  unique : (l.names.map Prod.fst).Nodup
  order : ∀ i j, i < c.program.atoms.size → j < c.program.atoms.size →
    c.program.atoms[i]!.file = c.program.atoms[j]!.file →
    (i < j ↔ c.program.atoms[i]!.data.index < c.program.atoms[j]!.data.index)
  asked : ∀ name start s k m, (name,start) ∈ l.names → name.dropPrefix? "__start_" = some s →
    c.link.source.index[name]? = some k → c.place k = .layout m →
    name = "__start_" ++ s.toString ∧ Asked c keep l more s.toString
  legacy : ∀ name ∈ [".tm_clone_table",".ctors",".dtors",".jcr"],
    (∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = name →
      i ∈ placed c.program keep) ∨
    ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = name →
      i ∉ (l.rows c.program keep ++ more).map Prod.fst

theorem ofOpen {c : Case} {ch : Chosen} {x : LayoutInput} {l : LayoutResult}
    {more : List (Nat × Nat)} {g j n i k a base flags : Nat}
    {old : ByteArray} {ws : Stores} {xs : List Relr.Dynamic.Place.Input} {gs : List Group}
    {first : Load} {rest : List Load}
    (fits : ch.Fits c.program) (stable : DriverRetainRoots.MergeStable c.program)
    (laid : Laid c (ch.keeps c.program) x l more)
    (ranges : Ranges c (ch.keeps c.program) l more)
    (symbol : DriverEntrySymbol.Input c.program g j n i)
    (bound : DriverEntrySymbol.Bound c.program k)
    (stores : ∀ addr, DriverEntrySymbol.resolve c.program ch c.places g = some addr →
      DriverEntrySymbol.WritesEntry ws addr)
    (startup : c.places.startup = some (a,a))
    (image : Image (write old ws) base c.program.options.execStack (first::rest))
    (rows : l.image.headers = (table base c.program.options.execStack (first::rest)).map access)
    (run : Relr.Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (first::rest))
    (tail : DriverLoadPages.Ordinary false gs)
    (small : base + ((groups flags xs gs).map DriverLoadPages.cost).sum ≤ 2^47)
    (ok : File.open (write old ws) c.places.startup = .ok c.file) :
    c.file.view.access = l.image.headers ∧ DriverOwesJoin.Layout c := by
  have written := (image.written (i := l.image) (image.reader run) rows).1
  obtain ⟨headers,stepped,pages⟩ := DriverHeaderLoads.ofOpen (p := c.program)
    (w := c.places) startup image run tail small ok
  have entry := (DriverEntrySymbol.entry_point symbol bound fits laid stores ok).2
  exact ⟨(DriverLoadAlign.opened ok).1.trans written.rows,
    DriverRetainRoots.layout fits stable laid entry
      (section_ranges laid ranges.unique ranges.order ranges.asked)
      (startup_tables laid ranges.legacy) headers stepped pages⟩

#print axioms ofOpen
end LinkReference.Equivalence.DriverLayoutBundle

import LinkArchiveExtract

/-! Use the same physical archive index first for extraction, then
for retained keys and occurrence numbering of precisely those files. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def scanSelected (table : LazyTable) (f : Hashes) (count : Nat)
    (r : Request) (j : Job) : Result (List InputRow) := do
  let (os,_) ← extractWith j.source.input f table count
  let blocks ← os.mapM (scanObject r)
  ok blocks.flatten

def numberSelected (table : LazyTable) (f : Hashes) (count : Nat) (ks : Retention)
    (n : Std.Usize) (r : Request) (j : Job) : Result (List Keys.Label) := do
  let xs ← scanSelected table f count r j
  let rows ← xs.mapM (Catalog.visitRow table f ks)
  Keys.gather n rows

def scanChosen (table : LazyTable) (f : Hashes) (bits : Flags) (r : Request) (j : Job) :=
  scanSelected table f (fromInput j.source.input f bits).capacity r j

def numberChosen (table : LazyTable) (f : Hashes) (bits : Flags) (ks : Retention)
    (n : Std.Usize) (r : Request) (j : Job) :=
  numberSelected table f (fromInput j.source.input f bits).capacity ks n r j

def Indexed (table : LazyTable) (f : Hashes) (bits : Flags)
    (p : Archive.Cache.Publication) (enabled : Bool) (flags : InputRow → Std.U32)
    (mode : GlobalValue.Mode) (r : Request) (j : Job) (out : ByteArray) :=
  let i := j.source.input
  let t := fromInput i f bits
  let ks := p.retained t table f r
  let d := t.metadata f ks
  ∃ s m, extract i f bits table = ok (select i,s) ∧ Mirrors i f t t.capacity s m ∧
    Selection.Represents m (select i) ∧ scanChosen table f bits r j = ok (activeRows r j) ∧
    ∃ n ns, decideRanges table enabled ks r j = ok (n,ns) ∧
      (n,ns) = (if useKeys table enabled ks r j then (t.limit,t.widths) else off) ∧
      numberChosen table f bits ks n r j = ok (occurrenceLabels d n r j) ∧
      PlacedImage false d n ns flags mode r j out

variable {f : Hashes} {bits : Flags} {table : LazyTable} {p : Archive.Cache.Publication}
    {r : Request} {j : Job} {out : ByteArray} {mode : GlobalValue.Mode}
    {enabled : Bool} {flags : InputRow → Std.U32}

theorem Dispatched.indexed (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (clear : Unambiguous j.source.input f) (fit : (fromInput j.source.input f bits).Fits)
    (built : (fromInput j.source.input f bits).Built table)
    (image : Dispatched (fromInput j.source.input f bits) table f p enabled flags mode r j out) :
    Indexed table f bits p enabled flags mode r j out := by
  obtain ⟨s,m,run,rep,model⟩ := extracted_files (named ready) clear fit built
  have same : scanChosen table f bits r j = scanActive r j := by
    unfold extract at run
    rw [scanChosen,scanSelected,run,bind_ok,scanActive,Selection.load_ok,bind_ok]
    rfl
  obtain ⟨n,ns,choose,ranges,labels,placed⟩ := image
  refine ⟨s,m,run,rep,model,same.trans (scan_active ready host).1,n,ns,choose,ranges,?_,placed⟩
  unfold scanChosen at same
  rw [numberChosen,numberSelected,same]
  exact labels

theorem link_indexed (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → (activeRows r j).length ≤ Std.Usize.max →
      ∀ f, NameInputs f r j → Unambiguous j.source.input f → ∀ bits,
        let t := fromInput j.source.input f bits
        t.Fits → ∀ table, t.Built table → ∀ p : Archive.Cache.Publication, p.Valid r j →
          ∀ enabled flags, Indexed table f bits p enabled flags mode r j out) := by
  obtain ⟨j,ready,run⟩ := link_dispatched mode ok host
  refine ⟨j,ready,?_⟩
  intro files size f input clear bits t fit table built p valid enabled flags
  exact (run files size f input t fit table built p valid enabled flags).indexed
    ready host.inMemory clear fit built

end LinkReference.Batch

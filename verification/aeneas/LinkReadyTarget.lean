import LinkReadySeed

/-! On a fresh link the selected target is independent of the
initial payload. Instantiate the fold with the translated constructor
for each separate name, even though a writer uses one fixed seed. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def StableTarget (choose : SelectorFn) (j : Job) (l : Layout) :=
  ∀ g g' q, decision choose j l g q = decision choose j l g' q

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {mode : GlobalValue.Mode}

theorem stable (ready : prepare r = .ok j) (image : Implements j l out)
    {keep : Selection.Eliminate}
    (masked : keep (select j.source.input) = ok (unmasked j.source.input)) (assign : AssignFn) :
    StableTarget (usingAssignment keep assign) j l := by
  rintro g g' ⟨_ | k,weak⟩
  · rfl
  simp only [decision,usingAssignment,usingSelection,Selection.catalog_ok ready masked,bind_ok,
    Interleaved.selected ready image.2.resolved,Interleaved.expected,seed]

theorem StableTarget.physical (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : Binding.InMemory r) :
    StableTarget (withMasks mode r (nativeDefinitions r)) j l := by
  intro g g' q
  simp only [decision,physical_selection mode ready host]
  exact stable ready image (Comdat.surviving_ok ready host) (GlobalValue.assign mode r j) g g' q

theorem StableTarget.lld (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (plain : ∀ k, OrdinaryName j k) :
    StableTarget (Batch.lld mode r) j l := by
  intro g g' q
  rw [decision,decision,lld_query ready host _ _ _ (fun k _ => plain k),
    lld_query ready host _ _ _ (fun k _ => plain k)]
  exact stable ready image (Comdat.surviving_ok ready host.inMemory) (GlobalValue.assign mode r j) g g' q

def readTargets (ps : List NamePart) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (addr : NameAddress) : Result (List (Option Destination)) := do
  let names ← readNames ps
  names.mapM (byName choose r j l addr)

def nameTargets (ps : List NamePart) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (addr : NameAddress) :=
  (joinedNames ps).map fun word => decision choose j l (initialInput addr word) (nameQuery r j word)

variable {d : NameData} {n : Std.Usize} {flags : InputRow → Std.U32} {ss : List Keys.Shard}
    {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table} {fs : List PackedFile} {ps : List NamePart}

theorem NameParts.targets (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) (choose : SelectorFn) (l : Layout) (addr : NameAddress) :
    readTargets ps choose r j l addr = ok (nameTargets ps choose r j l addr) ∧
      (nameTargets ps choose r j l addr).length = total.val := by
  have fit (word) (mem : word ∈ joinedNames ps) : word.val.length < 2^32 := by
    have present := List.mem_dedup.mp ((h.exact_names dir).mem_iff.mp (List.mem_map_of_mem mem))
    simpa [spellingOf] using dir.faith.length present
  refine ⟨?_,by rw [nameTargets,List.length_map,(h.read dir).2]⟩
  rw [readTargets,(h.read dir).1,bind_ok,nameTargets]
  generalize joinedNames ps = names at *
  induction names with
  | nil => rfl
  | cons word names ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp fit
    rw [List.mapM_cons,by_name _ _ _ _ _ small,bind_tc_ok,ih rest,bind_tc_ok]
    rfl

end LinkReference.Batch

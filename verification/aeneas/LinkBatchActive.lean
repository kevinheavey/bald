import LinkBatchInputs
import LinkBatchDeclarations

/-! Run the symbol reader once per selected file, even for an object
without an initialized section. Archive members use their physical file
indices. Command assignments occupy no file slot. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

structure InputRow where
  file : Nat
  index : Nat
  spelling : Spelling

def indexRows (file : Nat) (xs : List Spelling) : List InputRow :=
  xs.zipIdx.map fun (x,i) => ⟨file,i,x⟩

theorem indexed_row {file i : Nat} {x : Spelling} {xs : List Spelling} :
    (⟨file,i,x⟩ : InputRow) ∈ indexRows file xs ↔ xs[i]? = some x := by
  simp [indexRows,List.mk_mem_zipIdx_iff_getElem?]

def rowsOf (r : Request) (o : Object) : List InputRow :=
  match o.fileSlot with
  | none => []
  | some file => indexRows file (inputNames r file)

def activeRows (r : Request) (j : Job) := (select j.source.input).flatMap (rowsOf r)

def scanObject (r : Request) (o : Object) : Result (List InputRow) :=
  match o.fileSlot with
  | none => ok []
  | some file =>
    match r.members with
    | .error _ => fail .panic
    | .ok ms =>
      match (r.regular ++ ms)[file]? with
      | none => fail .arrayOutOfBounds
      | some b =>
        match readInfoAs 8 1 b with
        | .error _ => fail .panic
        | .ok f => do
          let xs ← scanNames b f
          ok (indexRows file xs)

def scanActive (r : Request) (j : Job) : Result (List InputRow) := do
  let os ← Selection.load j.source.input
  let blocks ← os.mapM (scanObject r)
  ok blocks.flatten

variable {r : Request} {j : Job} {o : Object}

theorem scan_object (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (mem : o ∈ select j.source.input) :
    scanObject r o = ok (rowsOf r o) ∧ ∀ x ∈ rowsOf r o, x.index < 2^32 := by
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) mem with cmd | ⟨idx,b,f,atFile,read,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    exact ⟨rfl,by simp [rowsOf,LinkOptions.command]⟩
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,atFile⟩)
  simp only [scanObject,rowsOf,decl.fileSlot,archive,atFile,read,inputNames,scan_declared read decl size,
    bind_ok]
  refine ⟨trivial,?_⟩
  intro x mem
  obtain ⟨⟨y,i⟩,atRow,rfl⟩ := List.mem_map.mp mem
  have inside := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp atRow)).1
  rw [names,List.length_map,List.length_drop,Array.length_toList] at inside
  change i < 2^32
  have := decl.count
  omega

private theorem scan_files (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (os : List Object) (sub : os ⊆ select j.source.input) :
    os.mapM (scanObject r) = ok (os.map (rowsOf r)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨hit,rest⟩ := List.cons_subset.mp sub
    rw [List.mapM_cons,(scan_object ready host hit).1,bind_tc_ok,ih rest,bind_tc_ok]
    rfl

theorem scan_active (ready : prepare r = .ok j) (host : Binding.InMemory r) :
    scanActive r j = ok (activeRows r j) ∧ ∀ x ∈ activeRows r j, x.index < 2^32 := by
  refine ⟨?_,?_⟩
  · rw [scanActive,Selection.load_ok,bind_ok,scan_files ready host _ (List.Subset.refl _),bind_ok]
    rfl
  · intro x h
    obtain ⟨o,mem,atRow⟩ := List.mem_flatMap.mp h
    exact (scan_object ready host mem).2 x atRow

end LinkReference.Batch

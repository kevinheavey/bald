import LinkBatchKindRows

/-! Only selected files are read. Command-line assignments have no
input slot. Mask losing groups before normalizing any COMMON type. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkObjects Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
open Interleaved
set_option maxHeartbeats 2400000

def objectDefinitions (r : Request) (o : Object) : Result (List Defn) :=
  match o.fileSlot with
  | none => ok o.defs
  | some file =>
    match r.members with
    | .error _ => fail .panic
    | .ok ms =>
      match (r.regular ++ ms)[file]? with
      | none => fail .arrayOutOfBounds
      | some b =>
        match readInfoAs 8 1 b with
        | .error _ => fail .panic
        | .ok f => fileDefinitions b f file

def nativeDefinitions (r : Request) (os : List Object) : Result (List Defn) := do
  let groups ← Comdat.collect r [] (os.flatMap Object.groups) (fun _ => none)
  let defs ← os.mapM (objectDefinitions r)
  ok (defs.flatten.filter fun d => !(Comdat.lost groups d.sectionId))

variable {r : Request} {j : Job} {o : Object}

theorem object_definitions (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (mem : o ∈ select j.source.input) :
    ∃ ds, objectDefinitions r o = ok ds ∧ ds.map canonical = o.defs := by
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) mem with cmd | ⟨idx,b,f,atFile,read,real,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    refine ⟨_,rfl,?_⟩
    simp [LinkOptions.command,List.map_map,Function.comp_def,canonical,Assignment.defn]
  · simp only [objectDefinitions,decl.fileSlot,archive,atFile,read]
    exact file_definitions real (host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,atFile⟩)) decl

private theorem ordered (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (os : List Object) (sub : os ⊆ select j.source.input) :
    ∃ blocks, os.mapM (objectDefinitions r) = ok blocks ∧
      blocks.flatten.map canonical = os.flatMap Object.defs := by
  induction os with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons o os ih =>
    obtain ⟨hit,rest⟩ := List.cons_subset.mp sub
    obtain ⟨ds,read,rows⟩ := object_definitions ready host hit
    obtain ⟨blocks,tail,eq⟩ := ih rest
    exact ⟨ds :: blocks,by rw [List.mapM_cons,read,bind_tc_ok,tail,bind_tc_ok]; rfl,by simp [rows,eq]⟩

theorem native_definitions (ready : prepare r = .ok j) (host : Binding.InMemory r) :
    ∃ ds, nativeDefinitions r (select j.source.input) = ok ds ∧ ds.map canonical = unmasked j.source.input := by
  obtain ⟨blocks,read,rows⟩ := ordered ready host _ (List.Subset.refl _)
  have init : Comdat.Sized r (fun _ => none) := by simp [Comdat.Sized]
  obtain ⟨t,run,_⟩ := Comdat.collected init [] _ (fun _ m => Comdat.valid ready host m)
  have eq := Comdat.surviving_ok ready host
  rw [Comdat.surviving,run,bind_ok] at eq
  have same (d : Defn) : (canonical d).sectionId = d.sectionId := by unfold canonical; split <;> rfl
  have normalized := eq
  rw [Result.ok.injEq] at normalized
  rw [← rows,List.filter_map] at normalized
  simp only [Function.comp_def,same] at normalized
  refine ⟨_,?_,normalized⟩
  rw [nativeDefinitions,run,bind_ok,read,bind_ok]

end LinkReference.Batch

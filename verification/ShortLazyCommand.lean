import ShortLazyInputs
import SystemLinkOriginFiles

/-! From a parsed static command to the actual arrays of selected files.
The premise compares inputs before either search, including archive order. -/
namespace Short.Ahead
open CoreLink (letters)
open SystemLink.Lazy

private theorem unchanged {ms : Pool} (all : ∀ m ∈ ms, Plain m.1) (opened : Object → Object) :
    onceEach (ms.map fun m => (if isLibrary m.1 then opened m.1 else m.1,m.2)) = ms := by
  have same : (ms.map fun m => (if isLibrary m.1 then opened m.1 else m.1,m.2)) = ms := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro m hm
    simp [(all m hm).static]
  rw [same]
  unfold onceEach
  dsimp only
  rw [List.filter_eq_self.mpr (by
    intro m hm
    simp [(all _ (List.fst_mem_of_mem_zipIdx hm)).static])]
  refine (List.map_congr_left (g := Prod.fst) ?_).trans (List.zipIdx_map_fst _ _)
  intro m hm
  simp [(all _ (List.fst_mem_of_mem_zipIdx hm)).static]

/-- Include byte identity in the input correspondence. The general theorem
also preserves arbitrary labels, e.g. archive and member identifiers. -/
@[instance_reducible] def bytesTag : Tag := ⟨fun o f => o.bytes = f.bytes⟩
attribute [local instance] bytesTag

private theorem files_of_pools {ms : Pool} {ds : List SystemLink.Candidate}
    (same : Pools ms ds) (all : ∀ m ∈ ms, Plain m.1) : SystemLink.Choosing.Pairs File ms ds := by
  induction same with
  | nil => exact .nil
  | cons f _ ih => exact .cons (file_of_fits f (all _ List.mem_cons_self)) (ih fun _ hm => all _ (List.mem_cons_of_mem _ hm))

theorem command_files {disk : Name → Option ByteArray} {words : List String} {cmd : Command}
    (parsed : Command.of disk words = some cmd)
    (mode : cmd.request.lld = some true) (program : cmd.request.shared = false)
    (defs : cmd.request.defined = []) (wrap : cmd.request.wrapped = [])
    (objects : ∀ m ∈ cmd.items.flatten.flatten, Plain m.1)
    {o : SystemLink.Options} (lazy : o.lazy = true)
    (plain : (SystemLink.request o).assigned = [])
    {entry : String} (start : cmd.request.entry = letters entry)
    (early : cmd.request.asked = (SystemLink.request o).early.map letters)
    (roots : (SystemLink.request o).wanted = [entry] ++ (SystemLink.request o).early)
    {xs : List SystemLink.Input} (static : ∀ i ∈ xs.flatMap flatten, ∀ l b, i ≠ .shared l b)
    (same : Pools cmd.items.flatten.flatten ((xs.flatMap flatten).flatMap fun x => (x.pools (SystemLink.request o).supplied).flatten))
    {out : SystemLink.Resolved × Option SystemLink.Scripted.Source} (ok : SystemLink.resolve o xs = .ok out)
    (opened : Object → Object := id) :
    (Command.inputs disk words opened).map (fun p => p.1.map (·.bytes)) = some (out.1.files.map (·.bytes)) := by
  obtain ⟨m,ok,_⟩ := SystemLink.resolve_attempt ok
  rw [SystemLink.attempt,lazy,ite_eq_left rfl] at ok
  have initial (n : String) : letters n ∈ cmd.request.asked ↔ n ∈ (SystemLink.request o).wanted ∧ n ∈ (SystemLink.request o).early := by
    simp [early,letters_eq,roots]
    exact Or.inr
  obtain ⟨c,_,_,_,done,_,size,each⟩ := reference_selects (r := SystemLink.asking o m) static plain initial roots (by exact fun _ h => h)
    (files_of_pools same objects) ok
  obtain ⟨_,noted,_⟩ := SystemLink.Request.collect_noted (SystemLink.asking o m) c
  rw [done,SystemLink.finish_files,noted.same.1]
  let x := (selectAhead cmd.request.asked [letters entry] [] cmd.items.flatten.flatten).1
  have bytes : x.map (·.bytes) = c.files.map (·.bytes) := by
    apply Array.ext
    · rw [Array.size_map,Array.size_map]; exact size.symm
    intro i hi hj
    rw [Array.getElem_map,Array.getElem_map]
    simp only [Array.size_map] at hi hj
    have b : x[i]!.bytes = c.files[i]!.bytes := (each i hi).tag
    rwa [getElem!_pos x i hi,getElem!_pos c.files i hj] at b
  have used : (selectAhead cmd.request.asked [letters entry] [] cmd.items.flatten.flatten).2 = [] := rfl
  simp only [Command.inputs,parsed,Option.bind_some,mode,ite_true,defs,wrap,program,start,unchanged objects opened,
    List.flatMap_nil,List.any_nil,Bool.false_eq_true,ite_false,Bool.false_and,List.filterMap_nil,List.append_nil,
    used,List.isEmpty_nil,Request.own,Array.empty_append,Option.map_some,aliased,Array.map_map]
  exact congrArg some bytes

#print axioms command_files
end Short.Ahead

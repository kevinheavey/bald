import LinkBatchInputs

/-! Recover a common query per global ID from physical input names.
The first occurrence need not be the defining one, or even strong. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

def meaning (route : Router) (r : Request) (j : Job) : Interpretation :=
  fun q => match (inputs r j).find? (fun s => decide (route s.bytes = q)) with
    | some s => s.query
    | none => (none,false)

/-- Only active files constrain the router. Distinct spellings must
stay distinct. Without a winner, fallback must be unambiguous. -/
structure Registered (route : Router) (ss : List Keys.Shard) (r : Request) (j : Job) : Prop where
  covered : ∀ x ∈ inputs r j, Keys.Admits ss (route x.bytes)
  separated : ∀ x ∈ inputs r j, ∀ y ∈ inputs r j, route x.bytes = route y.bytes → x.bytes = y.bytes
  fallback : ∀ x ∈ inputs r j, ∀ y ∈ inputs r j, x.bytes = y.bytes →
    x.weak = y.weak ∨ ∃ d, lookup j.source.input (key x.bytes) = some d

variable {route : Router} {ss : List Keys.Shard} {r : Request} {j : Job} {l : Layout}
    {out : ByteArray} {keep : Selection.Eliminate} {ms : List ByteArray}
    {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section}

theorem Registered.agrees (reg : Registered route ss r j)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (masked : keep (select j.source.input) = ok (unmasked j.source.input)) (assign : AssignFn)
    {x : Spelling} (mem : x ∈ inputs r j) :
    Equivalent (usingAssignment keep assign) j l (meaning route r j (route x.bytes)) x.query := by
  unfold meaning
  cases h : (inputs r j).find? (fun s => decide (route s.bytes = route x.bytes)) with
  | none => exact False.elim (List.find?_eq_none.mp h x mem (by simp))
  | some y =>
    have hit := List.mem_of_find?_eq_some h
    have eq := reg.separated y hit x mem (by simpa using List.find?_some h)
    intro g
    simp only [Spelling.query,← eq]
    exact (same_destination_iff ready image masked assign _ _ _ g).mpr (reg.fallback y hit x mem eq)

private theorem actual_slot (host : InCore r) (archive : r.members = .ok ms)
    (mem : p ∈ j.parts) (data : p.zeroFill = false)
    (src : Origin (r.regular ++ ms) p idx b f sec)
    {i : Nat} {q : Keys.Label} (hit : (labelsFor route r idx)[i]? = some q) :
    ∃ x ∈ inputs r j, route x.bytes = q ∧ symbolAt idx f (firstNonlocal f + i) = x.query := by
  obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have := host.size ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  rw [labelsFor,input_names archive src,List.getElem?_map] at hit
  obtain ⟨x,row,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨x,participates archive mem data src (List.mem_iff_getElem?.mpr ⟨i,row⟩),
    rfl,(name_slot src.2.1 parsed (by omega) row).2⟩

theorem Registered.file (reg : Registered route ss r j)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : InCore r)
    (masked : keep (select j.source.input) = ok (unmasked j.source.input)) (assign : AssignFn)
    (archive : r.members = .ok ms) (mem : p ∈ j.parts) (data : p.zeroFill = false)
    (src : Origin (r.regular ++ ms) p idx b f sec) :
    FileNames ss (labelsFor route r idx) idx f (Equivalent (usingAssignment keep assign) j l) ∧
    Interprets (meaning route r j) (labelsFor route r idx) idx f (Equivalent (usingAssignment keep assign) j l) := by
  have interpretation : Interprets (meaning route r j) (labelsFor route r idx) idx f
      (Equivalent (usingAssignment keep assign) j l) := by
    intro i q hit
    obtain ⟨x,active,rfl,query⟩ := actual_slot host archive mem data src hit
    rw [query]
    exact reg.agrees ready image masked assign active
  refine ⟨⟨?_,?_,?_⟩,interpretation⟩
  · obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
    have := host.size ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
    rw [labelsFor,List.length_map,input_names archive src]
    exact names_length src.2.1 parsed (by omega)
  · intro q member
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨x,active,rfl,_⟩ := actual_slot host archive mem data src hit
    exact reg.covered x active
  · intro i k q a b g
    exact (interpretation i q a g).symm.trans (interpretation k q b g)

end LinkReference.Batch

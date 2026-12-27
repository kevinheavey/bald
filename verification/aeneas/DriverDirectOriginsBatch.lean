import DriverDirectOrigins
import InputRanks

/-! The inputs to the direct-file caller before its write to origin.
The shared and ELF catalogs translate scan_ranks and object_file separately.
Neither translates expand_object, eager_unit_at or materialize. -/
open Aeneas Aeneas.Std Result
namespace bald_input_parse.DriverDirectOrigins
open bald_input_rank (scan_ranks)
open bald_input_rank.bald_args_common (Input)

variable {ρ : Type} [bald_input_rank.Foreign ρ]

/-- Every occurrence outside a group advances the rank, even a second
occurrence of exactly the same command-line input. -/
theorem ungrouped (xs : Slice (Input (σ := ρ))) (base : Std.U32)
    (room : base.val + 1024 * xs.length ≤ Std.U32.max)
    (groups : ∀ x ∈ xs.val, x.group = 0#u32) :
    ∃ rs, scan_ranks xs base = ok rs ∧ rs.val.length = xs.val.length ∧
      ∀ i (hi : i < rs.val.length), rs.val[i].val = base.val + 1024 * (i + 1) := by
  obtain ⟨rs,run,size,atIndex⟩ := InputRanks.scan_ranks_count xs base room
  refine ⟨rs,run,size,fun i hi => ?_⟩
  rw [atIndex i hi,List.countP_eq_length.mpr ?_,List.length_range]
  intro j hj
  have lt : j < xs.val.length := by
    have := List.mem_range.mp hj
    omega
  simp [InputRanks.starts,List.getElem?_eq_getElem lt,groups _ (List.getElem_mem lt)]

private theorem calls {α β γ : Type} {f : α → Result β} {g : γ → β}
    {xs : List α} {ys : List γ} (h : xs.mapM f = ok (ys.map g)) :
    List.Forall₂ (fun x y => f x = ok (g y)) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact .nil
    · cases ParseRun.same h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,head,h⟩ := ParseRun.bind_ok.mp h
    obtain ⟨bs,tail,h⟩ := ParseRun.bind_ok.mp h
    cases ys with
    | nil => cases ParseRun.same h
    | cons y ys =>
      have eq : b :: bs = g y :: ys.map g := ParseRun.same h
      cases eq
      exact .cons head (ih tail)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The successful parser calls in input order. The supplied disk maps a
borrowed command-line spelling to its bytes. This describes calls only,
without specifying a single field of the returned object. -/
theorem direct {par storage options} (disk : Str → Slice Std.U8)
    (xs : Slice (Input (σ := ρ))) (base : Std.U32)
    (room : base.val + 1024 * xs.length ≤ Std.U32.max)
    (groups : ∀ x ∈ xs.val, x.group = 0#u32)
    (path : Input (σ := ρ) → Str)
    (files : ∀ x ∈ xs.val, x.kind = .File (.Borrowed (path x)))
    {objects : List (bald_input_types.ObjectFile (σ := σ))}
    (runs : xs.val.mapM (fun x => object_file par storage (path x) (disk (path x)) options) =
      ok (objects.map fun u => .Ok (some u))) :
    ∃ rs, scan_ranks xs base = ok rs ∧ rs.val.length = xs.val.length ∧
      objects.length = xs.val.length ∧
      ∀ i (hi : i < xs.val.length), ∃ u rank native,
        objects[i]? = some u ∧ rs.val[i]? = some rank ∧
        u.name = path xs.val[i] ∧ xs.val[i].kind = .File (.Borrowed u.name) ∧
        object_file par storage u.name (disk u.name) options = ok (.Ok (some u)) ∧
        bald_input_storage.native_names.LinkStorage.has_native_name storage u.name = ok native ∧
        u.origin = initial native ∧ rank.val = base.val + 1024 * (i + 1) ∧
        u.origin.rank ≠ rank := by
  obtain ⟨rs,run,size,values⟩ := ungrouped xs base room groups
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp (calls runs)
  refine ⟨rs,run,size,len.symm,fun i hi => ?_⟩
  have hr : i < rs.val.length := by omega
  have ho : i < objects.length := by omega
  have parsed := each i hi ho
  have file := files _ (List.getElem_mem hi)
  simp only [List.get_eq_getElem] at parsed
  obtain ⟨spelling,_,native,query,origin⟩ := object_origin parsed
  refine ⟨objects[i],rs.val[i],native,List.getElem?_eq_getElem ho,List.getElem?_eq_getElem hr,
    spelling,by rw [spelling,file],by rw [spelling]; exact parsed,
    by rw [spelling,query],origin,values i hr,?_⟩
  rw [origin]
  intro eq
  have zero : rs.val[i].val = 0 := by rw [← eq]; rfl
  have := values i hr
  omega

#print axioms ungrouped
#print axioms direct

end bald_input_parse.DriverDirectOrigins

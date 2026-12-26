import GcRings

/-! The link-order suffix of `append_link_order_edges`. The parallel iterator is
outside the translation. Number files before filtering and allow the workers
to return the numbered jobs in any order. Each job calls the translated
`link_order_group`, including on files with no dependents. -/
namespace BaldStage.GcLinkOrder
open Aeneas Aeneas.Std bald_gc_closure.bald_gc_unwind
variable {τ : Type} [bald_gc_closure.Foreign τ]

/-- Outer none means the translation failed or the file number would wrap.
An ordinary file with no edges returns some none. -/
def job (p : GcFile τ × Nat) : Option (Option ArmedFdeGroup) :=
  if p.2 < 2^32 then
    match (link_order_group (UScalar.cast .Usize (⟨BitVec.ofNat 32 p.2⟩ : Std.U32)) p.1).match with
    | .ok r => some r
    | _ => none
  else none

private theorem number {n : Nat} (low : n < 2^32) : ∃ i : Std.Usize, i.val = n :=
  ⟨UScalar.cast .Usize (⟨BitVec.ofNat 32 n⟩ : Std.U32),by
    rw [U32.cast_Usize_val_eq]; exact Nat.mod_eq_of_lt low⟩

private theorem job_at {obj : GcFile τ} {i : Std.Usize} (low : i.val < 2^32) {r} :
    job (obj,i.val) = some r ↔ link_order_group i obj = .ok r := by
  have id : UScalar.cast .Usize (⟨BitVec.ofNat 32 i.val⟩ : Std.U32) = i := by
    rw [UScalar.eq_equiv,U32.cast_Usize_val_eq]
    exact Nat.mod_eq_of_lt low
  unfold job
  simp only [low,ite_true,id]
  rw [← Result.match.isOk]
  cases (link_order_group i obj).match <;> simp

/-- Filter only after all calls have returned. -/
def gather (jobs : List (GcFile τ × Nat)) : Option (List ArmedFdeGroup) :=
  (jobs.mapM job).map (List.filterMap id)

private theorem gathered {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ran : xs.mapM f = some ys) (y : β) : y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at ran; simp [ran]
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨z,h,rest,t,rfl⟩ := ran
    simp [ih t,h,eq_comm]

/-- What the driver appends after the frame groups. In the singleton path
the only possible job is the direct call with file number zero. -/
def Appended (objs : List (GcFile τ)) (frames out : List ArmedFdeGroup) : Prop :=
  ∃ jobs gs, List.Perm jobs objs.zipIdx ∧ gather jobs = some gs ∧ out = frames ++ gs

variable {objs : List (GcFile τ)} {frames groups : List ArmedFdeGroup}

/-- The direct call in the one-file branch pushes at most one group. -/
theorem singleton {obj : GcFile τ} {r} (ran : link_order_group 0#usize obj = .ok r) :
    Appended [obj] frames (frames ++ r.toList) := by
  have one : job (obj,0) = some r := (job_at (i := 0#usize) (by decide)).mpr ran
  refine ⟨[(obj,0)],r.toList,List.Perm.refl _,?_,rfl⟩
  cases r <;> simp [gather,one]

/-- Exactly the field `GcDriven.orders`, with the frame prefix cancelled. -/
theorem orders (run : Appended objs frames (frames ++ groups)) (few : objs.length < 2^32) :
    ∀ G, G ∈ groups ↔ ∃ (fi : Std.Usize) (obj : GcFile τ), objs[fi.val]? = some obj ∧
      link_order_group fi obj = .ok (some G) := by
  obtain ⟨jobs,gs,perm,ran,eq⟩ := run
  obtain rfl := List.append_cancel_left eq
  obtain ⟨rs,calls,rfl⟩ := Option.map_eq_some_iff.mp ran
  intro G
  simp only [List.mem_filterMap,id_eq,exists_eq_right,gathered calls]
  constructor
  · rintro ⟨⟨obj,n⟩,mem,made⟩
    have here : objs[n]? = some obj := List.mk_mem_zipIdx_iff_getElem?.mp (perm.mem_iff.mp mem)
    have low := (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨i,rfl⟩ := number (n := n) (by omega)
    exact ⟨i,obj,here,(job_at (by omega)).mp made⟩
  · rintro ⟨i,obj,here,made⟩
    have low := (List.getElem?_eq_some_iff.mp here).choose
    exact ⟨(obj,i.val),perm.mem_iff.mpr (List.mk_mem_zipIdx_iff_getElem?.mpr here),(job_at (by omega)).mpr made⟩

/-- The parser's bounds suffice for every schedule. In particular there is
no additional assumption that a translated call returned successfully. -/
structure Sized (obj : GcFile τ) : Prop where
  sections : obj.sections.val.length < 2^32
  few : obj.link_order_sections.val.length < 2^32
  listed : ∀ i ∈ obj.link_order_sections.val, i.val < obj.sections.val.length

theorem total (few : objs.length < 2^32) (sizes : ∀ o ∈ objs, Sized o)
    {jobs} (perm : List.Perm jobs objs.zipIdx) :
    ∃ gs, gather jobs = some gs ∧ ∀ g ∈ gs, OwnedSections.Tight g := by
  have each : ∀ j ∈ jobs, ∃ r, job j = some r ∧ ∀ g, r = some g → OwnedSections.Tight g := by
    rintro ⟨obj,n⟩ mem
    have here : objs[n]? = some obj := List.mk_mem_zipIdx_iff_getElem?.mp (perm.mem_iff.mp mem)
    have low := (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨i,rfl⟩ := number (n := n) (by omega)
    have sz := sizes obj (List.mem_of_getElem? here)
    obtain ⟨r,ran,tight,_⟩ := OwnedSections.group_exact i obj (by omega) sz.sections sz.few sz.listed
    exact ⟨r,(job_at (by omega)).mpr ran,tight⟩
  have all : ∃ rs, jobs.mapM job = some rs := by
    clear perm
    induction jobs with
    | nil => exact ⟨[],rfl⟩
    | cons j js ih =>
      obtain ⟨r,ran,_⟩ := each j (by simp)
      obtain ⟨rs,rest⟩ := ih (fun k m => each k (by simp [m]))
      exact ⟨r :: rs,by simp [ran,rest]⟩
  obtain ⟨rs,ran⟩ := all
  refine ⟨rs.filterMap id,by simp [gather,ran],?_⟩
  intro g mem
  obtain ⟨r,mr,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,mj,h⟩ := (gathered ran r).mp mr
  obtain ⟨_,h',tight⟩ := each j mj
  exact tight g ((Option.some.inj (h'.symm.trans h)).trans eq)

/-- The driver enumerates all files once, then passes along the groups
returned by that schedule. Termination of the jobs is proved separately. -/
def Scheduled (objs : List (GcFile τ)) (groups : List ArmedFdeGroup) : Prop :=
  ∃ jobs, List.Perm jobs objs.zipIdx ∧ ∀ gs, gather jobs = some gs → groups = gs

theorem Scheduled.append (h : Scheduled objs groups) (few : objs.length < 2^32)
    (sizes : ∀ o ∈ objs, Sized o) (frames : List ArmedFdeGroup) :
    Appended objs frames (frames ++ groups) ∧ ∀ g ∈ groups, OwnedSections.Tight g := by
  obtain ⟨jobs,perm,pass⟩ := h
  obtain ⟨gs,ran,tight⟩ := total few sizes perm
  rw [pass gs ran]
  exact ⟨⟨jobs,gs,perm,ran,rfl⟩,tight⟩

/-- What one file contributes, before packing adjacent dependents of the
same owner into one record. Preserve the ARM fallback of the Rust code. -/
def edges (obj : GcFile τ) (n : Nat) : List (GcSection × GcSection) :=
  if obj.may_have_link_order = false ∧ obj.e_machine.val ≠ 40 then [] else
    OwnedSections.owned ⟨BitVec.ofNat 32 n⟩ obj.sections.val
      (if obj.e_machine.val ≠ 40 ∧ obj.link_order_sections.val ≠ []
       then obj.link_order_sections.val.map (·.val) else List.range obj.sections.val.length)

/-- What the chase can follow, directly in terms of the file headers.
This also excludes edges between different files and edges from a frame
group that happened to precede the link-order suffix. -/
theorem kept (run : Appended objs frames (frames ++ groups)) (few : objs.length < 2^32)
    (sizes : ∀ o ∈ objs, Sized o) (a t : GcSection) :
    ChaseWaiting.Kept groups a t ↔ ∃ p ∈ objs.zipIdx, (a,t) ∈ edges p.1 p.2 := by
  constructor
  · rintro ⟨g,mem,k⟩
    obtain ⟨i,obj,here,made⟩ := (orders run few g).mp mem
    have low := (List.getElem?_eq_some_iff.mp here).choose
    have sz := sizes obj (List.mem_of_getElem? here)
    obtain ⟨r,ran,_,is⟩ := OwnedSections.group_exact i obj (by omega) sz.sections sz.few sz.listed
    obtain rfl : some g = r := by simpa using made.symm.trans ran
    refine ⟨(obj,i.val),List.mk_mem_zipIdx_iff_getElem?.mpr here,?_⟩
    change (a,t) ∈ edges obj i.val
    unfold edges
    rw [← is]
    exact kept_pairs.mp k
  · rintro ⟨⟨obj,n⟩,mem,pair⟩
    have here := List.mk_mem_zipIdx_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨i,rfl⟩ := number (n := n) (by omega)
    have sz := sizes obj (List.mem_of_getElem? here)
    obtain ⟨r,ran,_,is⟩ := OwnedSections.group_exact i obj (by omega) sz.sections sz.few sz.listed
    change (a,t) ∈ edges obj i.val at pair
    unfold edges at pair
    rw [← is] at pair
    cases r with
    | none => cases pair
    | some g => exact ⟨g,(orders run few g).mpr ⟨i,obj,here,ran⟩,kept_pairs.mpr pair⟩

#print axioms singleton
#print axioms Scheduled.append
#print axioms kept
#print axioms orders
#print axioms total
end BaldStage.GcLinkOrder

import ComdatWalk

/-! The Rust fast path for files without groups skips the shard walks. Check its
initial masks against the translated general path, before legacy linkonce. -/
namespace DriverPassKeep
open Aeneas Aeneas.Std Result bald_resolve_comdat
open bald_resolve_comdat.bald_input_types (ObjectFile ComdatGroup)
open alloc.vec (Vec)

variable {σ : Type} [Foreign σ] {files : Slice (ObjectFile (σ := σ))}

/-- Only the parser's table bounds are needed. No hash, signature or uniqueness law. -/
structure Ungrouped (files : Slice (ObjectFile (σ := σ))) : Prop where
  few : files.val.length ≤ Std.U32.max
  empty : ∀ f ∈ files.val, f.comdat_groups.val = []
  tables : ∀ f ∈ files.val, ∀ sh < 16, Tables f sh

def direct : Slice Std.Usize := Slice.from [] (by simp)

theorem Ungrouped.shard (h : Ungrouped files) (sh : Std.Usize) (small : sh.val < 16) :
    ∃ seen, walk_shard files direct sh [] () (Vec.new _) = ok (seen,(),Vec.new _) := by
  have inside : ∀ fi ∈ turns files direct, fi.val < files.val.length := by
    intro fi m
    rw [turns,ite_eq_left (show direct.val = [] from rfl)] at m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    simp
  have tables := fun f m => h.tables f m sh.val small
  have nil : offered files sh.val (turns files direct) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro fi _
    cases e : files.val[fi.val]? with
    | none => rfl
    | some f =>
      have mem := List.mem_of_getElem? e
      have order : f.comdat_order.val = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro g mg
        have := (tables f mem).groups g mg
        simp [h.empty f mem] at this
      simp [claims,order]
  obtain ⟨seen,next,ran,out⟩ := walk_exact files direct sh small h.few (.inl rfl) inside tables
    (Vec.new _) (by simp [nil])
  have eq : next = Vec.new _ := (Vec.eq_iff _ _).mpr (by simpa [nil,repeated] using out)
  exact ⟨seen,by rw [ran,eq]⟩

/-- One translated result at each shard index. A permutation allows the
file-order sort before mask construction. -/
def Collected (files : Slice (ObjectFile (σ := σ))) (rows : Slice (Vec LostGroup)) : Prop :=
  rows.val.length = 16 ∧ ∀ (sh : Std.Usize) row, sh.val < 16 → rows.val[sh.val]? = some row →
    ∃ seen next, walk_shard files direct sh [] () (Vec.new _) = ok (seen,(),next) ∧ row.val.Perm next.val

def initial : Slice (Vec LostGroup) :=
  Slice.from (List.replicate 16 (Vec.new _)) (by rw [List.length_replicate]; scalar_tac)

theorem Ungrouped.collect (h : Ungrouped files) : Collected files initial := by
  refine ⟨by simp [initial],?_⟩
  intro sh row small at_
  have mem := List.mem_of_getElem? at_
  change row ∈ List.replicate 16 (Vec.new _) at mem
  obtain rfl : row = Vec.new _ := (List.mem_replicate.mp mem).2
  obtain ⟨seen,ran⟩ := h.shard sh small
  exact ⟨seen,_,ran,.refl _⟩

/-- No mask allocation and a known byte count of zero, even for an empty file. -/
theorem Ungrouped.fill (h : Ungrouped files) {rows : Slice (Vec LostGroup)} (runs : Collected files rows)
    (file : Std.U32) (groups : Slice ComdatGroup) (sections : Std.Usize)
    (starts : Slice Std.Usize) (restart : Bool) (ready : Cursors rows file.val starts 0 restart) :
    maskResult rows file groups sections starts restart = ok (some (none,some 0#u64)) := by
  have empty : ∀ row ∈ rows.val, row.val = [] := by
    intro row m
    obtain ⟨j,at_⟩ := List.getElem?_of_mem m
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [runs.1] at lt
    let sh := UScalar.ofNatCore (ty := .Usize) j (by scalar_tac)
    have num : sh.val = j := by simp [sh]
    have small : sh.val < 16 := num.symm ▸ lt
    obtain ⟨seen,next,ran,perm⟩ := runs.2 sh row small (by rw [num]; exact at_)
    obtain ⟨_,eq⟩ := h.shard sh small
    rw [eq] at ran
    have same : next = Vec.new _ := by simp at ran; exact ran.2.symm
    rw [same] at perm
    exact List.Perm.eq_nil perm
  have own_ : own rows.val file = [] :=
    List.flatMap_eq_nil_iff.mpr fun row m => by simp [empty row m]
  obtain ⟨out,ran,bad,marks⟩ := mask_exact rows file groups sections starts restart ready
    (fun row m => by simp [empty row m]) (by simp [own_]) (by simp [own_])
  obtain _ | ⟨mask,dropped⟩ := out
  · simp [own_] at bad
  obtain ⟨mark,count⟩ := marks mask dropped rfl
  rw [own_] at mark count
  cases mask with
  | some v => exact absurd rfl mark.1
  | none =>
    have zero : dropped = some 0#u64 := by
      cases dropped with
      | none => simp [saved] at count
      | some n =>
        apply congrArg some
        apply UScalar.eq_of_val_eq
        simpa [saved] using count
    rwa [zero] at ran

#print axioms Ungrouped.shard
#print axioms Ungrouped.collect
#print axioms Ungrouped.fill
end DriverPassKeep

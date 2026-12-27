import DriverBindRegionsCalls

/-! The successful MIR cut already fixes the lengths of both zip
operands. Read the actual allocated tokens, including zero-width cuts. -/
open Aeneas Aeneas.Std DriverBindRegions
namespace LinkReference.Equivalence.DriverClashDispatch

private theorem pieces {A : Type} (P : A → Prop) {mode : Bool} {rs : List Row}
    {xs : List A} {ys : List (List A)}
    (cut : DriverBindRegions.split mode rs xs = some ys) (fresh : ∀ x ∈ xs, P x) :
    ys.length = rs.length ∧
      ∀ zs ∈ ys, zs.length ≤ xs.length ∧ ∀ z ∈ zs, P z := by
  induction rs generalizing xs ys with
  | nil => simp [DriverBindRegions.split] at cut; simp [cut]
  | cons a rs ih =>
    rw [DriverBindRegions.split] at cut
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cut
    obtain ⟨_,_,tail,more,rfl⟩ := cut
    obtain ⟨len,all⟩ := ih more (fun x h => fresh x (List.mem_of_mem_drop h))
    refine ⟨by simp [len],?_⟩
    intro zs mem
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨List.length_take_le' _ _,fun z h => fresh z (List.mem_of_mem_take h)⟩
    · exact ⟨(all zs inside).1.trans (by simp),(all zs inside).2⟩

private theorem mapped {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (ran : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at ran; simp [ran]
  | cons a xs ih =>
    rw [List.mapM_cons] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨b,head,bs,tail,rfl⟩ := ran
    obtain ⟨len,all⟩ := ih tail
    refine ⟨by simp [len],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨x,member,eq⟩ := all y h
      exact ⟨x,List.mem_cons_of_mem _ member,eq⟩

structure Partition {G : Type} (ns : Slice Row) (t : Trace (Option G)) : Prop where
  count : t.calls.length = ns.val.length
  spaces : ∀ w ∈ t.calls, w.globals.length ≤ Std.Usize.max ∧
    w.sections.length ≤ Std.Usize.max ∧ ∀ c ∈ w.globals, c = none

/-- The sole allocation condition is that the uninitialized slots
are fresh. No premise about any of the slices passed to workers. -/
theorem partition {G : Type} {ns : Slice Row} {t : Trace (Option G)}
    {alloc : Nat → Option (List (Option G))} {enabled : Bool}
    (fresh : ∀ n xs, alloc n = some xs → ∀ c ∈ xs, c = none)
    (mid : resolveMid ns [] enabled alloc = some t) : Partition ns t := by
  unfold resolveMid at mid
  split at mid <;> try contradiction
  rename_i count bs _
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mid
  obtain ⟨spare,got,_,_,gs,splitG,ss,splitS,calls,ran,rfl⟩ := mid
  obtain ⟨gl,g⟩ := pieces (· = none) splitG (fun c h => fresh _ _ got c (List.mem_of_mem_take h))
  obtain ⟨sl,s⟩ := pieces (fun _ => True) splitS (by simp)
  obtain ⟨length,all⟩ := mapped ran
  have max : count.val ≤ Std.Usize.max := by scalar_tac
  refine ⟨by simpa [work,gl,sl] using length,?_⟩
  intro w mem
  obtain ⟨⟨⟨⟨row,cells⟩,secs⟩,j⟩,here,call⟩ := all w mem
  obtain ⟨z,idx⟩ := List.mem_iff_getElem?.mp here
  rw [work,List.getElem?_zipIdx] at idx
  obtain ⟨pair,h,eq⟩ := Option.map_eq_some_iff.mp idx
  cases eq
  obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp h
  have cell := g cells (List.mem_of_getElem? (List.getElem?_zip_eq_some.mp left).2)
  have sec := (s secs (List.mem_of_getElem? right)).1
  simp only [resolveShard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at call
  obtain ⟨_,_,_,_,rfl⟩ := call
  refine ⟨cell.1.trans ((List.length_take_le ..).trans max),?_,cell.2⟩
  simp only [List.length_replicate] at sec
  exact sec.trans (by split <;> omega)

#print axioms partition
end LinkReference.Equivalence.DriverClashDispatch

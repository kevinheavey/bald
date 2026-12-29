import DriverSerialJobsFresh

/-! Look up a contribution in the actual traversal of files and headers,
before and after the scatter. Both implications are needed here. -/
open Aeneas Aeneas.Std Result BaldStage
namespace DriverSerialJobs.Fresh
set_option maxHeartbeats 1500000

private theorem bindSome {α β : Type} {m : Option α} {k : α → Option β} {b : β} :
    (m >>= k) = some b ↔ ∃ a, m = some a ∧ k a = some b := Option.bind_eq_some_iff

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ran : xs.mapM f = some ys) (j : Nat) (y : β) :
    ys[j]? = some y ↔ ∃ a, xs[j]? = some a ∧ f a = some y := by
  induction xs generalizing ys j with
  | nil =>
    simp at ran
    subst ys
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    cases h : f x with
    | none => simp [h] at ran
    | some b =>
      cases t : xs.mapM f with
      | none => simp [h,t] at ran
      | some bs =>
        simp [h,t] at ran
        subst ys
        cases j with
        | zero => simp [h]
        | succ j => exact ih t j

private theorem length_eq {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ran : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp at ran
    subst ys
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,bindSome,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨_,_,bs,t,rfl⟩ := ran
    rw [List.length_cons,List.length_cons,ih t]

private theorem indexed {α β : Type} {f : α → Nat → Option β} {xs : List α} {ys : List β}
    (ran : xs.zipIdx.mapM (fun x => f x.1 x.2) = some ys) (j : Nat) (y : β) :
    ys[j]? = some y ↔ ∃ a, xs[j]? = some a ∧ f a j = some y := by
  rw [mapped ran,List.getElem?_zipIdx]
  cases xs[j]? <;> simp

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {us : List (Parsed τ)} {s : Sections} {v : Addresses}

private theorem in_file {u : Parsed τ} {f : Nat} {xs : List bald_output_build.Input}
    (ran : file s v u f = some xs) (e : bald_output_build.Input) :
    e ∈ xs ↔ ∃ i h, u.file.sections.val[i]? = some h ∧ candidate s v f i h = some (some e) := by
  unfold file at ran
  simp only [bindSome,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨row,made,rfl⟩ := ran
  have eq := indexed (f := fun h i => candidate s v f i h) made
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨_,mem,rfl⟩
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨i,(eq i _).mp at_⟩
  · rintro ⟨i,h,at_,yes⟩
    exact ⟨some e,List.mem_iff_getElem?.mpr ⟨i,(eq i _).mpr ⟨h,at_,yes⟩⟩,rfl⟩

/-- A job exists at a serial slot exactly for a live placement from a
parsed file. The slot itself is determined by the scheduler's spans. -/
theorem coverage {chunks : Chunks} {files spans total}
    (found : scan us s v = some chunks) (run : Scheduled chunks files spans total)
    (f : Nat) (e : bald_output_build.Input) :
    (∃ k, (⟨f,k,e⟩ : Copy) ∈ ordered chunks spans) ↔
      e.size.val ≠ 0 ∧ ∃ u i h, us[f]? = some u ∧ u.file.sections.val[i]? = some h ∧
        candidate s v f i h = some (some e) := by
  unfold scan at found
  simp only [bindSome,Option.pure_def,Option.some.injEq] at found
  obtain ⟨_,_,fs,made,rfl⟩ := found
  have atFile := indexed (f := file s v) made f
  have mem := occurs 0 f fs e
  rw [Nat.zero_add] at mem
  simp only [run.complete.mem_iff,inputs,List.flatten_singleton,mem]
  constructor
  · rintro ⟨row,at_,inside,live⟩
    obtain ⟨u,hit,got⟩ := (atFile row).mp at_
    obtain ⟨i,h,header,job⟩ := (in_file got e).mp inside
    exact ⟨live,u,i,h,hit,header,job⟩
  · rintro ⟨live,u,i,h,hit,header,job⟩
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    have len := length_eq made
    rw [List.length_zipIdx] at len
    have at_ := List.getElem?_eq_getElem (show f < fs.length by omega)
    obtain ⟨u',hit',got⟩ := (atFile _).mp at_
    rw [hit] at hit'
    cases hit'
    exact ⟨_,at_,(in_file got e).mpr ⟨i,h,header,job⟩,live⟩

open bald_output_apply_x86_64_section DriverSerialCaller

variable {σ L : Type} [Foreign σ] [ForeignCalls σ] [Rust.Hooks σ] {inner : Inner}

/-- Specialize the writer theorem to the parsed traversal. The caller
supplies local field plans and placement bounds, never a job list, the
serial order, or a result of calling the writer. -/
theorem contents (speaks : Apply.Speaks σ) (c : LinkRoutes.Calls (inner.types τ))
    (a : Supply σ L τ) (old : Select σ L τ) (x : Settings) (b : Binding τ)
    (fields : Nat → Nat → Fields) {chunks : Chunks} (found : scan us s v = some chunks)
    (valid : (request (a x us b s v) chunks found).Valid)
    (localPlan : ∀ q ∈ inputs chunks,
      Ready us (prepare (context (a x us b s v).seed v) q) (fields q.file q.input.index.val)) :
    let r := request (a x us b s v) chunks found
    let chosen := select (source a) old
    ∃ files spans total, r.schedule = ok (files,spans,total) ∧
      Scheduled chunks files spans total ∧
      (writer c chosen).jobs x us b s v = some (r.parts spans) ∧
      (install c chosen).contents x us b s v =
        reference r.notes [] (r.parts spans) (r.plans fields spans) := by
  obtain ⟨files,spans,total,ran,scheduled,jobs,_,answer⟩ :=
    written speaks c (source a) old x us b s v fields (selected a x b found) valid localPlan
  exact ⟨files,spans,total,ran,scheduled,jobs,answer⟩

#print axioms contents
#print axioms coverage
end DriverSerialJobs.Fresh

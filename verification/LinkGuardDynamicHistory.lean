import LinkGuardDynamicAgreement

/-! Each path uses the last successful publication at that path,
including sparse recoveries. A failed command is never a predecessor. -/
namespace LinkGuardDynamic
open LinkDelta.Dynamic
open LinkHistoryDynamic (Role Publication)
open LinkObjects.Observed (Kind Plan Produced)
open Relr Relr.Elf Relr.Store

def latest (start : Option ByteArray) (path : Nat) (entries : List (Proposal × Except String Image)) :=
  entries.foldl (fun prev (e,out) =>
    match out with
    | .error _ => prev
    | .ok u => if path = e.dst then some u.file else prev) start

theorem last (fs : Files) (es : List Proposal) (path : Nat) :
    (run fs es).2 path = latest (fs path) path (es.zip (run fs es).1) := by
  induction es generalizing fs with
  | nil => rfl
  | cons e es ih =>
    simp only [run,List.zip_cons_cons]
    rw [ih]
    cases repair fs e <;> simp [latest,next,publish,Except.map,install]

/-- The comparison for every position is relative to the actual inputs
at this step. It does not require the prefix or the proposal to pass a
separate replay. -/
theorem at_edit (fs : Files) (xs : List Proposal) (e : Proposal) (ys : List Proposal) :
    let prior := (run fs xs).2
    let out := repair prior e
    (run fs (xs ++ e :: ys)).1[xs.length]? = some out ∧
    Step prior e out (rebuild prior e.command.edit) ∧
    (run fs (xs ++ e :: ys)).2 = (run (next prior e out) ys).2 := by
  induction xs generalizing fs with
  | nil => exact ⟨rfl,correct fs e,rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append,run,List.length_cons,List.getElem?_cons_succ]
    exact ih _

variable {fs : Files} {e : Proposal} {b : ByteArray} {k : Kind} {p : Plan}
  {r : Request} {role : Role}

theorem native (ok : repair fs e = .ok ⟨b,none⟩) :
    Produced (fs e.dst) e.kind e.plan b ∧
      ∃ ref, rebuild fs e.command.edit = .ok ref ∧ Nonempty (View fs b e.command ref) := by
  have rel := correct fs e
  rw [ok] at rel
  generalize rebuild fs e.command.edit = a at rel ⊢
  cases rel with
  | native made v => exact ⟨made,_,rfl,⟨v⟩⟩

/-- Reuse all role-specific binding and execution results, using the
published dependencies on both sides of this particular comparison. -/
theorem ordinary (ok : repair fs ⟨.ordinary r role,k,p⟩ = .ok ⟨b,none⟩) :
    Nonempty (Publication ⟨fs,fs⟩ r role k p b) := by
  obtain ⟨made,_,_,⟨v⟩⟩ := native ok
  change Produced (fs r.dst) k p b at made
  have good : k.success := by
    cases made with
    | full route => rcases route with rfl | rfl <;> rfl
    | hit | patch | replace => rfl
  cases v with
  | ordinary ready used a => exact ⟨⟨_,_,ready,used,good,made,a⟩⟩

theorem tls {system}
    (ok : repair fs ⟨.tls r role system,k,p⟩ = .ok ⟨b,none⟩) :
    Produced (fs r.dst) k p b ∧
    ∃ t ref, LinkHistoryTls.target r role system fs = .ok t ∧ t.fresh = .ok ref ∧
      Nonempty (LinkHistoryTls.Agreement b ref t t) := by
  obtain ⟨made,_,_,⟨v⟩⟩ := native ok
  cases v with
  | tls ready linked a => exact ⟨made,_,_,ready,linked,⟨a⟩⟩

theorem fast {xs ys : List Proposal}
    (emitted : (run fs (xs ++ e :: ys)).1[xs.length]? = some (.ok ⟨b,none⟩))
    (warm : e.kind.warm) :
    let prior := (run fs xs).2
    ∃ before ws ref, latest (fs e.dst) e.dst (xs.zip (run fs xs).1) = some before ∧
      ByteStore.batch (LinkDelta.resize before b.size) ws = some b ∧
      bytes b = queue (bytes (LinkDelta.resize before b.size)) ws ∧
      rebuild prior e.command.edit = .ok ref ∧ Nonempty (View prior b e.command ref) := by
  obtain ⟨nth,_,_⟩ := at_edit fs xs e ys
  obtain ⟨made,ref,linked,v⟩ := native (Option.some.inj (nth.symm.trans emitted))
  obtain ⟨before,ws,prev,_,wrote,exactBytes⟩ := made.fast warm
  exact ⟨before,ws,ref,(last fs xs e.dst).symm.trans prev,wrote,exactBytes,linked,v⟩

end LinkGuardDynamic

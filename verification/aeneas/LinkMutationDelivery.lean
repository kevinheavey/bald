import LinkMutationBatch

/-! Empty patch programs bypass staging. They can still reach publish,
pass an empty dirty vector to the digest service and update the cache.
There is no newly installed image on this path. A null-link verdict
bypasses PatchImage altogether and is a different case. -/
namespace LinkPatch.Mutation.Batch
open Aeneas Aeneas.Std Relr Relr.Store Relr.Elf Partition Route

def prepared (s : Services) := s.opened && s.mapped && s.headers && s.validated

def idle (s : Services) : Effect Field.Buffer :=
  if !prepared s then refused
  else if !s.published then ⟨none,some [],none,none,true,false⟩
  else ⟨none,some [],none,if s.digests then some [] else none,false,true⟩

inductive Skip (s : Services) : Effect Field.Buffer → Prop where
  | declined (paths : decoded = some ()) (failed : prepared s = false) : Skip s refused
  | failed (paths : decoded = some ()) (ready : prepared s) (error : s.published = false) :
      Skip s ⟨none,some [],none,none,true,false⟩
  | unchanged (paths : decoded = some ()) (ready : prepared s) (published : s.published) :
      Skip s ⟨none,some [],none,if s.digests then some [] else none,false,true⟩

theorem skipped (s : Services) (e : Effect Field.Buffer) :
    Skip s e ↔ e = idle s := by
  constructor
  · intro seen
    cases seen with
    | declined _ h => simp [idle,h]
    | failed _ h k => simp [idle,h,k]
    | unchanged _ h k => simp [idle,h,k]
  · rintro rfl
    cases h : prepared s with
    | false => simpa [idle,h] using Skip.declined controls h
    | true =>
      cases k : s.published with
      | false => simpa [idle,h,k] using Skip.failed controls h k
      | true => simpa [idle,h,k] using Skip.unchanged controls h k

def deliver (s : Services) (here : Bool) (k : Nat) (ops : List Mixed.Operation)
    (sort : List Copy → List Copy) (old : Field.Buffer) :=
  if ops.isEmpty then Skip s else Run s here k ops sort old

def outcome (s : Services) (here : Bool) (k : Nat) (ops : List Mixed.Operation)
    (out : Field.Buffer) :=
  if ops.isEmpty then idle s else result s (used here k ops) out (Mixed.dirty ops)

theorem quiet (s : Services) (old : Field.Buffer) (here : Bool) (k : Nat) (sort) (e)
    (ran : deliver s here k [] sort old e) :
    e.wrote = none ∧ e.installed = none ∧ (e.commit ↔ prepared s ∧ s.published) ∧
      (e.forwarded = some [] ↔ prepared s) ∧
      (e.note = some [] ↔ prepared s ∧ s.published ∧ s.digests) := by
  rw [(skipped s e).mp ran]
  cases h : prepared s <;> cases k : s.published <;> cases d : s.digests <;>
    simp [idle,refused,h,k,d]

variable {old : ByteArray} {before now : List ByteArray} {p : Predict.Prediction}
    {hashed : Bool} {ops : List Mixed.Operation}

theorem determined (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (perm : ops.Perm (Mixed.forecast old p))
    (here : Bool) (k : Nat) :
    ∃ host fits, (ops = [] → p.out = old) ∧
      ∀ sort, Ordered (sort (Mixed.sections ops)) (Mixed.sections ops) →
        ∀ s final, deliver s here k ops sort (Field.buffer old host) final ↔
          final = outcome s here k ops (Field.buffer p.out fits) := by
  have host : old.size ≤ Std.Usize.max := by omega
  have wrote := (Mixed.scheduled made perm).2.2.2.1
  have fits : p.out.size ≤ Std.Usize.max := (ByteStore.batchExact _ _ _ wrote).1.trans_le host
  refine ⟨host,fits,?_,?_⟩
  · intro empty
    subst ops
    exact (Option.some.inj wrote).symm
  · intro sort order s final
    cases ops with
    | nil => exact skipped s final
    | cons op ops =>
      obtain ⟨_,_,run⟩ := effect capacity made perm order (by simp) s here k
      exact run final

end LinkPatch.Mutation.Batch
#print axioms LinkPatch.Mutation.Batch.quiet
#print axioms LinkPatch.Mutation.Batch.determined

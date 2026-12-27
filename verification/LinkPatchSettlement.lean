import LinkPatchCompletion
import LinkPatchPartition
import LinkPartial
import LinkRollback

/-! One executable tracked by the transaction after a successful in-place
patch, with the command keys in an open Linux cache. A working name
consumes the old inode. A direct patch leaves it visible while writing.
Neither has a saved copy of the predecessor. -/
namespace LinkPatch.Settlement
open Completion LinkTransaction

def dirty (ops : List Copy) :=
  ops.flatMap fun c => [(c.base,Partition.finish c),(c.base,Partition.finish c)]

inductive Location where
  | working | direct
  deriving DecidableEq, Repr

variable {α : Type}

def vacant : LinkRollback.Trace := [.stat,.statError,.install,.installed,.vacant]

def install (loc : Location) (new : α) : LinkRollback.Names α :=
  match loc with
  | .working => LinkRollback.swap none new true vacant
  | .direct => ⟨some new,none⟩

theorem publication (new : α) :
    vacant ∈ LinkRollback.Mir.swap ∧ LinkRollback.Stable none (α := α) true vacant ∧
    [.item,.swap,.unstage,.ok,.absent] ∈ Mir.rename ∧
    [.install,.ok,.success] ∈ Mir.publish ∧
    ∀ loc, install loc new = ⟨some new,none⟩ :=
  ⟨by decide,by simp [LinkRollback.Stable,vacant],by decide,by decide,
    fun loc => by cases loc <;> rfl⟩

def settle (loc : Location) (new : α) (stop : Stop) (change : LinkRollback.Change α) :
    LinkRollback.Outcome α :=
  let state := install loc new
  if stop.ok then ⟨state,false⟩ else LinkRollback.reverse state change

theorem committed (loc : Location) (new : α) (change : LinkRollback.Change α) :
    .rollback ∉ (calls true .success).runtime ∧
    (calls true .success).commit = [.publish,.ok,.clear,.success] ∧
    settle loc new .success change = ⟨⟨some new,none⟩,false⟩ :=
  ⟨(accepted true).2.2,(accepted true).2.1,by cases loc <;> rfl⟩

theorem aborted (loc : Location) (new outsider : α) {s : Stop} (h : s ≠ .success) :
    .rollback ∈ (calls true s).runtime ∧ .abandon ∈ (calls true s).runtime ∧
    settle loc new s .quiet = ⟨⟨none,none⟩,false⟩ ∧
    settle loc new s .removeError = ⟨⟨some new,none⟩,true⟩ ∧
    settle loc new s (.occupied outsider) = ⟨⟨some outsider,none⟩,true⟩ := by
  obtain ⟨r,a,_⟩ := Completion.rollback true h
  refine ⟨r,a,?_⟩
  simp only [settle,Stop.ok,decide_eq_true_eq,ite_eq_right h,(publication new).2.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

/-- The lease refused the patch. The full link wrote a separate working
file and the dependency check failed before its first rename. -/
def retained (old fresh : α) : LinkRollback.Outcome α :=
  LinkRollback.finish (some old) ⟨fresh,false,[],true,false⟩ .quiet

theorem declined (old fresh : α) :
    (calls false .dependency).verdict = .patchError ∧
    (calls false .dependency).reuse = false ∧
    .publish ∉ (calls false .dependency).complete ∧
    .rollback ∈ (calls false .dependency).runtime ∧ [.check,.cold] ∈ Mir.abandon ∧
    retained old fresh = ⟨⟨some old,none⟩,false⟩ :=
  ⟨rfl,rfl,(dependency false).1,(Completion.rollback false (by decide)).1,by decide,rfl⟩

def recovery (error : Bool) : Trace :=
  if error then [.rollback,.err,.report] else [.rollback,.ok]

def late :=
  let c := calls true .dependency
  c.complete ++ c.runtime.dropWhile (· != .complete)

theorem attempted (error : Bool) :
    fastRecovery late (recovery error) =
      [([.validate,.reports,.dependency,.dependencyError,.failure,
        .complete,.err,.refused] : Trace) ++ recovery error ++
       ([.check,.fast,.withdraw,.loaded,.openCache,.ok,
         .renameKey,.strictKey,.writeBoth,.collect,.failure] : Trace)] :=
  late_fast_recovery _ (dependency true).2.2 _ (by cases error <;> decide)

open LinkPartial

/-- Withdrawal also runs when removal fails. The interface reports
write outcomes independently. Each key retains exactly the suffix
beyond the reported prefix and output identity bytes do not change. -/
theorem withdrawal {cache tmp final : Bytes} {r s : Nat} {a b : Bool}
    (rename : Writes zeros 112 8 cache r a tmp) (strict : Writes zeros 32 8 tmp s b final) :
    final = withdraw cache r s ∧
    ((a && b) = true ↔ r = 8 ∧ s = 8) ∧
    Agree final cache 120 80 ∧
    (Agree final zeros 112 8 ↔ Agree cache zeros (112+r) (8-r)) ∧
    (Agree final zeros 32 8 ↔ Agree cache zeros (32+s) (8-s)) := by
  obtain ⟨rfl,both,_⟩ := withdrawal_exact rename strict
  exact ⟨rfl,both,keys_and_identity _ _ _ (exact_prefix rename).1 (exact_prefix strict).1⟩

theorem withdrawn (cache : Bytes) :
    let final := withdraw cache 8 8
    Agree final zeros 112 8 ∧ Agree final zeros 32 8 ∧
    (∀ i, ¬ (112 ≤ i ∧ i < 120) → ¬ (32 ≤ i ∧ i < 40) → final i = cache i) := by
  intro final
  obtain ⟨_,r,s⟩ := keys_and_identity cache 8 8 (by decide) (by decide)
  refine ⟨r.mpr (by intro i lo hi; omega),s.mpr (by intro i lo hi; omega),?_⟩
  dsimp only [final]
  rw [words]
  intro i hi lo
  simp [copy,hi,lo]

end LinkPatch.Settlement

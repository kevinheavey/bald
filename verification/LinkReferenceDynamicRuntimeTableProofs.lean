import LinkReferenceDynamicRuntimeHandlers
import LinkReferenceDynamicRuntimeFrameProofs
import LinkReferenceDynamicSourceProofs

/-! The control bytes of an installed exception table survive every
loader schedule. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open Exceptions (Table)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {a : Source} {t : Table}

theorem loadedTable {d : Directory} {stop p : Nat} (ok : a.Installed s.obj s.rows d stop p)
    (valid : a.Valid t) (u : Schedule s) (history : List Call) :
    let m := u.mem history
    let n := a.body.payload.length
    a.loaded p m = a.data ∧ (a.decode (a.loaded p m)).toOption = some t ∧
    ∀ i < control t, (read m p n)[i]? = a.body.payload[i]? := by
  have same : a.loaded p (u.mem history) = a.data := by
    unfold Source.loaded
    rw [preserved u history ok.1.2.2 (Nat.le_refl _) (Nat.le_refl _)]
    exact ok.2.2.2.2.2
  refine ⟨same,by rw [same]; exact valid.1,?_⟩
  intro i lt
  rw [← maskControl valid _ lt,← maskControl valid a.body.payload lt]
  exact congrArg (fun data => data[i]?) same

theorem attachedData {c : Catalog s} {ds : Classes s} {ref f}
    (ok : Attached c ds ref f a) (valid : a.Valid t) (u : Schedule s) (history : List Call) :
    a.loaded f.lsda (u.mem history) = a.data := by
  unfold Attached at ok
  split at ok
  · exact (loadedTable ok.2.2.2.1 valid u history).1
  · contradiction

end LinkReference.Dynamic.RuntimeCompare.Unwind

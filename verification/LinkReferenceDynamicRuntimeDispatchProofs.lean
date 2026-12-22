import LinkReferenceDynamicRuntimeClassProofs
import LinkReferenceDynamicRuntimeTableProofs

/-! Follow a loaded indirect PC-relative address, then read the
selected slot. The resolver contract covers external and interposed
symbols. A locally linked personality needs only the load bias. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (File)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)
open Exceptions (Language TypeEntry)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {m : File}
  {bias : Nat} {resolve : Import → Nat} {lookup : Name → Nat}
  {ds : Classes s} {a : Source} {f : Frame} {ref : Bool}

def indirect (m : File) (bias field : Nat) :=
  peek 8 m (rip (bias+field) (peek 4 m field)-bias)

def TypeValue (ds : Classes s) (bias : Nat) (resolve : Import → Nat)
    (lookup : Name → Nat) (name : Name) (key : Option Name) (v : Nat) :=
  if Cxx.imported name then v = resolve (typeImport name)
  else ∃ d ∈ ds.nodes, d.name = name ∧ (key = none ∨ key = some name) ∧
    v = chosen bias lookup d.address key

theorem resolved (bind : Resolution s m bias resolve lookup) {p : Nat} {name : Name}
    (ok : Resolved ds p name) :
    TypeValue ds bias resolve lookup name
      (if Cxx.imported name then none else weakName s.obj s.rows p) (peek 8 m p) := by
  unfold Resolved at ok
  unfold TypeValue
  split at ok <;> rename_i known
  · rw [ite_eq_left known]
    rcases ok with ⟨imp,_,row⟩ | ⟨d,_,copy,row⟩
    · exact bind.external imp (.inl row)
    · rw [← bind.copy copy]
      exact row.elim bind.relative (fun r => bind.destination copy (.inl r))
  · obtain ⟨d,live,eq,ptr⟩ := ok
    simp only [ite_eq_right known]
    subst name
    exact ⟨d,live,rfl,classPointer bind (ds.valid d live).2.2.1 ptr⟩

theorem loadedType (u : Schedule s) (history : List Call)
    (bind : Resolution s (u.mem history) bias resolve lookup)
    {d : Directory} {stop : Nat} (ok : a.Installed s.obj s.rows d stop f.lsda)
    {t : TypeEntry} (typed : Typed ds ref f a t) :
    TypeValue ds bias resolve lookup t.name (weakType s f a t)
      (indirect (u.mem history) bias (a.target f t)) := by
  obtain ⟨lo,hi,_,_,rel,bound⟩ := typed
  have eq := address u history bias ok.1.2.2 (by unfold Source.target; omega)
    (by unfold Source.target field; omega) rel
  rw [indirect,eq,Nat.add_sub_cancel_left]
  exact resolved bind bound

def PersonalityValue (s : Scan x b) (ref : Bool) (bias : Nat) (resolve : Import → Nat)
    (l : Language) (v : Nat) :=
  if l = .staticRust then
    ∃ q, q.label.name = RustStd.personality ∧ Caller s ref q ∧ v = bias+q.address
  else v = resolve (personality l)

theorem personalityValue (bind : Resolution s m bias resolve lookup) {l : Language} {p : Nat}
    (req : Dispatch s ref l p) :
    PersonalityValue s ref bias resolve l (peek 8 m p) := by
  unfold Dispatch at req
  unfold PersonalityValue
  split at req <;> rename_i kind
  · obtain ⟨_,_,name,q,_,eq,caller,row⟩ := req
    rw [ite_eq_left kind]
    exact ⟨q,eq ▸ name,caller,bind.relative row⟩
  · rw [ite_eq_right kind]
    exact bind.external req.1 (.inl req.2.2)

def Loaded (ds : Classes s) (ref : Bool) (a : Source) (f : Frame) (t : Exceptions.Table)
    (m : File) (bias : Nat) (resolve : Import → Nat) (lookup : Name → Nat) :=
  let payload := a.loaded f.lsda m
  rip (bias+(f.row.fde+17)) (peek 4 m (f.row.fde+17)) = bias+f.lsda ∧
  PersonalityValue s ref bias resolve a.language (indirect m bias (f.cie+19)) ∧
  payload = a.data ∧ (a.decode payload).toOption = some t ∧
  (∀ off, inspectSite a f.lsda m off = select t off) ∧
  ∀ k ∈ a.body.types, TypeValue ds bias resolve lookup k.name (weakType s f a k)
    (indirect m bias (a.target f k))

theorem loadedHandler (u : Schedule s) (history : List Call)
    (bind : Resolution s (u.mem history) bias resolve lookup)
    {c : Catalog s} {t : Exceptions.Table} (valid : a.Valid t) (live : f ∈ c.frames)
    (attached : Attached c ds ref f a) :
    Loaded ds ref a f t (u.mem history) bias resolve lookup := by
  unfold Attached at attached
  cases kind : f.kind with
  | regular | startup => simp [kind] at attached
  | handler slot =>
    simp only [kind] at attached
    obtain ⟨_,_,req,installed,typed⟩ := attached
    obtain ⟨_,lsda,personal⟩ := handlers c u history bias live kind
    obtain ⟨payload,decode,_⟩ := loadedTable installed valid u history
    refine ⟨lsda,?_,payload,decode,?_,fun k h => loadedType u history bind installed (typed k h)⟩
    · rw [indirect,personal,Nat.add_sub_cancel_left]
      exact personalityValue bind req
    · intro off
      simp only [inspectSite,decode,Option.bind_some]

end LinkReference.Dynamic.RuntimeCompare.Unwind

import LinkHistoryRead
import LinkReferenceDynamicChainEffects

/-! Relate the actual final object bytes in two independent executions.
Partial aliases can have different offsets in their defining objects.
The newest store to a byte wins, even through a different name. -/
namespace LinkHistoryDynamic.Mutation
open LinkReference.Dynamic LinkReference.Dynamic.Compare
open Chain

variable {j : Job} {b : ByteArray} {libs : List InputFile} {a : Scope.Agreement j b libs}
  {g : Group j b} {es : List Event} {n : Nat}

def Aliased (es : List Event) : Prop :=
  ∃ e ∈ updates es, ∃ k ∈ e.names, ∃ q ∈ e.names, k.symbol ≠ q.symbol

instance (es) : Decidable (Aliased es) := by unfold Aliased; infer_instance

structure Observation (a : Scope.Agreement j b libs) (status : Nat) extends Read.Observation a status where
  written : Aliased trace

def check (a : Scope.Agreement j b libs) (status : Nat) : Except String (Observation a status) := do
  let r ← Read.check a status
  if hit : Aliased r.trace then return ⟨r,hit⟩
  throw "expected an executed write through overlapping object names"

/-- The same *set* of public names denotes this physical byte, at the
address chosen by this layout. Its value at this point in the run is
independent of each DSO's earlier binding history. -/
def Visible (g : Group j b) (t : Cpu g) (e : Edit) (v : Nat) :=
  ∃ p, (∀ k, k ∈ e.names ↔ locate (catalog g) k = some p) ∧
    ∃ o : Member g, o.val.dir.soname = p.1 ∧ Writable o.val p.2 1 ∧
      ∀ h, modified g h t.heap o p.2 = v

private theorem last {e : Edit} {k : Label} {xs : List Edit} (mem : e ∈ xs) (name : k ∈ e.names) :
    ∃ v, stored xs k = some v := by
  have rev := List.mem_reverse.mpr mem
  unfold stored
  generalize xs.reverse = ys at *
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases hit : k ∈ y.names
    · exact ⟨y.byte,by simp [hit]⟩
    rcases List.mem_cons.mp rev with eq | tail
    · exact (hit (eq ▸ name)).elim
    obtain ⟨v,found⟩ := ih tail
    exact ⟨v,by simp [hit,found]⟩

/-- A prefix can end just before the raw entry, or at process exit. -/
structure Applied (g : Group j b) (es : List Event) (t : Cpu g) : Prop where
  valid : ∀ e ∈ updates es, Approved g e
  value : ∀ k, stored (updates es) k =
    (locate (catalog g) k).bind (fun p => t.heap.lookup p)

theorem applied {t : Cpu g} (run : Final g es n t) : Applied g es t :=
  ⟨(effects run.choose_spec.2).1,outcome run⟩

theorem Applied.visible {t : Cpu g} {e k v} (run : Applied g es t) (mem : e ∈ updates es)
    (name : k ∈ e.names) (value : stored (updates es) k = some v) :
    Visible g t e v ∧ ∀ q ∈ e.names, stored (updates es) q = some v := by
  obtain ⟨p,_,names,_,o,member,owner,safe⟩ := approved (run.valid e mem)
  have aliases : ∀ q, q ∈ e.names ↔ locate (catalog g) q = some p := by
    intro q
    rw [names,namedByte]
  have byte := run.value k
  rw [value,(aliases k).mp name,Option.bind_some] at byte
  refine ⟨⟨p,aliases,⟨o,member⟩,owner,safe,fun h => ?_⟩,fun q listed => ?_⟩
  · simp [modified,owner,← byte]
  · rw [run.value,(aliases q).mp listed,Option.bind_some,byte]

theorem visible {t : Cpu g} {e k v} (run : Final g es n t) (mem : e ∈ updates es)
    (name : k ∈ e.names) (value : stored (updates es) k = some v) :
    Visible g t e v ∧ ∀ q ∈ e.names, stored (updates es) q = some v :=
  (applied run).visible mem name value

theorem matching {l : Cpu a.left} {r : Cpu a.right}
    (left : Applied a.left es l) (right : Applied a.right es r) :
    ∀ e ∈ updates es, ∃ v, (∀ k ∈ e.names, stored (updates es) k = some v) ∧
      Visible a.left l e v ∧ Visible a.right r e v := by
  intro e mem
  obtain ⟨_,pos,_⟩ := approved (left.valid e mem)
  obtain ⟨k,head,_⟩ := Option.bind_eq_some_iff.mp pos
  have name : k ∈ e.names := List.mem_of_mem_head? head
  obtain ⟨v,found⟩ := last mem name
  have both := left.visible mem name found
  exact ⟨v,both.2,both.1,(right.visible mem name found).1⟩

def SameState (a : Scope.Agreement j b libs) (es : List Event) (n : Nat) :=
  ∃ l r, Final a.left es n l ∧ Final a.right es n r ∧
    (∀ k, (locate (catalog a.left) k).bind (fun p => l.heap.lookup p) =
      (locate (catalog a.right) k).bind (fun p => r.heap.lookup p)) ∧
    ∀ e ∈ updates es, ∃ v, (∀ k ∈ e.names, stored (updates es) k = some v) ∧
      Visible a.left l e v ∧ Visible a.right r e v

theorem state (h : Read.Observation a n) : SameState a h.trace n := by
  obtain ⟨_,_,first,second⟩ := h.exits
  obtain ⟨l,left⟩ := final first
  obtain ⟨r,right⟩ := final second
  exact ⟨l,r,left,right,fun k => (outcome left k).symm.trans (outcome right k),
    matching (applied left) (applied right)⟩

end LinkHistoryDynamic.Mutation

import LinkHistoryRead
import LinkReferenceDynamicChainEffects

/-! Relate the actual final object bytes in two independent executions.
Partial aliases can have different offsets in their defining objects.
The newest store to a byte wins, even through a different name. -/
namespace LinkHistoryDynamic.Mutation
open LinkReference.Dynamic LinkReference.Dynamic.Compare
open Chain

variable {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} [Chain.Program src files] [Chain.Program dst others]
  {g : Loaded src files} {left : Loaded src files} {right : Loaded dst others}
  {es : List Event} {n : Nat}

def Aliased (es : List Event) : Prop :=
  ∃ e ∈ updates es, ∃ k ∈ e.names, ∃ q ∈ e.names, k.symbol ≠ q.symbol

instance (es) : Decidable (Aliased es) := by unfold Aliased; infer_instance

structure Observation (left : Loaded src files) (right : Loaded dst others) (status fuel : Nat)
    extends Read.Observation left right status fuel where
  written : Aliased trace

def check {status fuel : Nat} (t : Chain.Twin left right status fuel) : Except String (Observation left right status fuel) := do
  let r ← Read.check t
  if hit : Aliased r.trace then return ⟨r,hit⟩
  throw "expected an executed write through overlapping object names"

/-- The same *set* of public names denotes this physical byte, at the
address chosen by this layout. Its value at this point in the run is
independent of each DSO's earlier binding history. -/
def Visible (g : Loaded src files) (t : Cpu g) (e : Edit) (v : Nat) :=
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
structure Applied (g : Loaded src files) (es : List Event) (t : Cpu g) : Prop where
  valid : ∀ e ∈ updates es, Approved g e
  value : ∀ k, stored (updates es) k =
    (locate (catalog g) k).bind (fun p => t.heap.lookup p)

theorem applied {t : Cpu g} (run : Final g es n t) : Applied g es t :=
  ⟨(effects run.choose_spec.2).1,outcome run⟩

omit [Chain.Program src files] in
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

omit [Chain.Program src files] [Chain.Program dst others] in
theorem matching {l : Cpu left} {r : Cpu right}
    (here : Applied left es l) (there : Applied right es r) :
    ∀ e ∈ updates es, ∃ v, (∀ k ∈ e.names, stored (updates es) k = some v) ∧
      Visible left l e v ∧ Visible right r e v := by
  intro e mem
  obtain ⟨_,pos,_⟩ := approved (here.valid e mem)
  obtain ⟨k,head,_⟩ := Option.bind_eq_some_iff.mp pos
  have name : k ∈ e.names := List.mem_of_mem_head? head
  obtain ⟨v,found⟩ := last mem name
  have both := here.visible mem name found
  exact ⟨v,both.2,both.1,(there.visible mem name found).1⟩

def SameState (left : Loaded src files) (right : Loaded dst others) (es : List Event) (n : Nat) :=
  ∃ l r, Final left es n l ∧ Final right es n r ∧
    (∀ k, (locate (catalog left) k).bind (fun p => l.heap.lookup p) =
      (locate (catalog right) k).bind (fun p => r.heap.lookup p)) ∧
    ∀ e ∈ updates es, ∃ v, (∀ k ∈ e.names, stored (updates es) k = some v) ∧
      Visible left l e v ∧ Visible right r e v

theorem state {fuel : Nat} (h : Chain.Twin left right n fuel) : SameState left right h.trace n := by
  obtain ⟨_,first,second⟩ := h.exits
  obtain ⟨l,here⟩ := final first
  obtain ⟨r,there⟩ := final second
  exact ⟨l,r,here,there,fun k => (outcome here k).symm.trans (outcome there k),
    matching (applied here) (applied there)⟩

end LinkHistoryDynamic.Mutation

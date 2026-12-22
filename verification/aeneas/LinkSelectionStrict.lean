import LinkSelectionReplay
import LinkBindingStrict

/-! Replay the same input stream with LLD duplicate handling. The
absence of a GNU unique definition is required only for this name. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkObjects LinkReference.Extracted
open bald_resolve_binding.bald_input_types
namespace LinkReference.Interleaved
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def lldUpdate (p : Inputs) (cur : Cursor) (d : Defn) : Result Cursor := do
  if d.common.isSome then update p cur d
  else
    let next ← stepWith p cur.2 d (bindingByte d) true
    ok (cur.1,next)

def lldReplay (p : Inputs) (k : Nat) : List Defn → Cursor → Result Cursor
  | [], cur => ok cur
  | d :: ds, cur => do
    let next ← if d.key = k then lldUpdate p cur d else ok cur
    lldReplay p k ds next

def lldSelect (p : Inputs) (k : Nat) (ds : List Defn) : Result (Resolution InputSymbolId) := do
  let cur ← lldReplay p k ds (false,false,start p.initial)
  ok (decision p k cur)

private theorem clean (p : Inputs) (k : Nat) (ds : List Defn) :
    (after p k ds).2.2.unique = 0#u8 := by
  unfold after represent
  split
  · rfl
  · unfold image
    split <;> rfl

theorem plain_update (p : Inputs) (cur : Cursor) (d : Defn)
    (fresh : cur.2.2.unique = 0#u8) (plain : d.binding ≠ 10) :
    lldUpdate p cur d = update p cur d := by
  have ne : bindingByte d ≠ 10#u8 := by
    by_cases h : d.binding < 16
    · exact fun bad => plain ((binding_value h).symm.trans (congrArg UScalar.val bad))
    rw [bindingByte,ite_eq_right h]
    decide
  rw [lldUpdate]
  split
  · rfl
  · rename_i no
    rw [update,ite_eq_right no,step,stepWith,stepWith,LinkBinding.Extracted.policies fresh _ ne]

theorem policies_update (p : Inputs) (k : Nat) (ds : List Defn)
    (d : Defn) (plain : d.binding ≠ 10) :
    lldUpdate p (after p k ds) d = update p (after p k ds) d :=
  plain_update p _ d (clean p k ds) plain

theorem policies_replay (p : Inputs) (k : Nat) (before ds : List Defn)
    (fit : ∀ d ∈ Selector.rows (before ++ ds) k, Selector.Fits d)
    (plain : ∀ d ∈ Selector.rows ds k, d.binding ≠ 10) :
    lldReplay p k ds (after p k before) = ok (after p k (before ++ ds)) := by
  induction ds generalizing before with
  | nil => simp [lldReplay]
  | cons d ds ih =>
    have first := resumed p k before [d] (by
      intro x m
      apply fit
      obtain ⟨member,key⟩ := List.mem_filter.mp m
      rw [List.mem_append,List.mem_singleton] at member
      exact List.mem_filter.mpr ⟨List.mem_append.mpr
        (member.imp_right fun eq => List.mem_cons.mpr (.inl eq)),key⟩)
    simp only [replay,Std.bind_pure] at first
    have rest := ih (before ++ [d]) (by simpa using fit) (by
      intro x m
      apply plain
      exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩)
    rw [List.append_assoc,List.singleton_append] at rest
    rw [lldReplay]
    by_cases key : d.key = k
    · rw [ite_eq_left key] at first ⊢
      rw [policies_update _ _ _ _ (plain d (List.mem_filter.mpr ⟨List.mem_cons_self,by simp [key]⟩)),
        first,bind_ok,rest]
    · rw [ite_eq_right key] at first ⊢
      rw [first,bind_ok,rest]

theorem policies_select {r : Request} {j : Job} (ready : prepare r = .ok j)
    (p : Inputs) (k : Nat)
    (plain : ∀ d ∈ Selector.rows (unmasked j.source.input) k, d.binding ≠ 10) :
    lldSelect p k (unmasked j.source.input) = select p k (unmasked j.source.input) := by
  have run := policies_replay p k [] _ (by simpa using Selector.inputs ready (k := k)) plain
  rw [List.nil_append] at run
  change lldReplay p k _ (false,false,start p.initial) = _ at run
  rw [lldSelect,select,run,replay_ok _ _ _ (Selector.inputs ready)]

end LinkReference.Interleaved

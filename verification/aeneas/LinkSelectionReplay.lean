import LinkSelectionUpdate

/-! Pass each Global returned by Rust to the next update of its
name, including tentative declarations. At the end a COMMON is
identified by the key and the maxima read back from that Global. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkObjects LinkReference.Extracted
open bald_resolve_binding.bald_input_types

namespace LinkReference.Interleaved
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def replay (p : Inputs) (k : Nat) : List Defn → Cursor → Result Cursor
  | [], cur => ok cur
  | d :: ds, cur => do
    let next ← if d.key = k then update p cur d else ok cur
    replay p k ds next

def after (p : Inputs) (k : Nat) (ds : List Defn) :=
  represent p (Selector.summary ds k) (Selector.installed ds k)

theorem resumed (p : Inputs) (k : Nat) (before ds : List Defn)
    (fit : ∀ d ∈ Selector.rows (before ++ ds) k, Selector.Fits d) :
    replay p k ds (after p k before) = ok (after p k (before ++ ds)) := by
  induction ds generalizing before with
  | nil => simp [replay]
  | cons d ds ih =>
    have rest := ih (before ++ [d]) (by simpa using fit)
    rw [List.append_assoc,List.singleton_append] at rest
    have one :
        (if d.key = k then update p (after p k before) d else ok (after p k before)) =
          ok (after p k (before ++ [d])) := by
      rw [after,after,Selector.append,Selector.append_installed]
      by_cases key : d.key = k
      · simp only [key,ite_true,true_and]
        by_cases yes : d.common = none
        · simp [ordinary_update _ _ _ d yes,yes]
        have valid := fit d (List.mem_filter.mpr ⟨by simp,by simp [key]⟩)
        have init : ∀ x ∈ Selector.rows before k, Selector.Fits x := by
          intro x m
          apply fit
          simp [Selector.rows] at m ⊢
          exact .inl m
        rw [common_update _ _ _ d yes valid (Selector.fits init) Selector.uninstalled]
        simp [Option.isSome_iff_ne_none.mpr yes]
      · simp [key]
    rw [replay,one,bind_ok]
    exact rest

theorem replay_ok (p : Inputs) (k : Nat) (ds : List Defn)
    (fit : ∀ d ∈ Selector.rows ds k, Selector.Fits d) :
    replay p k ds (false,false,start p.initial) = ok (after p k ds) := by
  have run := resumed p k [] ds (by simpa using fit)
  rw [List.nil_append] at run
  exact run

def decision (p : Inputs) (k : Nat) (cur : Cursor) : Resolution InputSymbolId :=
  let (collision,g) := cur.2
  if collision then .duplicate
  else if g.rank.val = 0 then .missing
  else match g.def with
    | .Section id => .resolved id
    | .Common size align => .resolved (p.symbol (Common.defn ⟨k,[],size.val,align.val,false⟩))
    | _ => .missing

def expected (p : Inputs) (b : Binding) : Resolution InputSymbolId :=
  if b.collision then .duplicate
  else match b.winner with
    | some d => .resolved (p.symbol d)
    | none => .missing

theorem decision_ok (p : Inputs) (k : Nat) (s : Selector.Summary) (cleared : Bool)
    (bounds : s.size < 2^64 ∧ s.alignment < 2^64) (kind : Std.U8 := 1#u8) :
    decision p k (represent p s cleared kind) = expected p (s.effective k) := by
  cases h : s.pending with
  | true =>
    simp [decision,represent,h,expected,Selector.Summary.effective,Selector.Summary.storage,
      storage,Native.scalar_ok bounds.1,Native.scalar_ok bounds.2]
  | false =>
    cases old : s.ordinary.winner with
    | none => simp [decision,represent,h,image,old,start,expected,Selector.Summary.effective]
    | some z =>
      cases w : z.weak <;>
        simp [decision,represent,h,image,old,w,tagged,expected,Selector.Summary.effective]

def select (p : Inputs) (k : Nat) (ds : List Defn) : Result (Resolution InputSymbolId) := do
  let cur ← replay p k ds (false,false,start p.initial)
  ok (decision p k cur)

theorem selected {r : Request} {j : Job} (ready : prepare r = .ok j)
    (sound : Sound j.source.input) (p : Inputs) (k : Nat) :
    select p k (unmasked j.source.input) = ok (expected p (spec (candidates j.source.input k))) := by
  rw [select,replay_ok _ _ _ (Selector.inputs ready),bind_ok,after,
    decision_ok _ _ _ _ (Selector.fits (Selector.inputs ready)),Selector.effective _ sound]

end LinkReference.Interleaved

import LinkRetainedPlacement

/-! Reserve space before writing any bytes. Both the load mapping
and relocated bytes follow from the planner and sparse writer.
Neither a candidate audit nor a fresh writer enters the repair. -/
namespace LinkRetained
open LinkObjects LinkPlan LinkReference Relr.Elf
open LinkDelta (Answer Update commit result)

set_option maxRecDepth 4096

structure Edit where
  request : Request
  extra : Cache := []

def rows (s : State) (j : Job) (extra : Cache) :=
  LinkComdat.updateMir j.source (extra ++ s.cache.rows)

def memo (s : State) (j : Job) (extra : Cache) (reserved : Bool) : Memo :=
  let l := layout j
  ⟨rows s j extra,j.parts.map (remember l),l,reserved⟩

def message := "unrepresentable layout or relocation"

def write (s : State) (extra : Cache) (j : Job) (reserved : Bool) : Answer s :=
  let pending := LinkDelta.prepare s.input (extra ++ s.cache.rows) j.source (layout j) (directory j)
  LinkDelta.finish s pending (memo s j extra reserved) message (fun _ => .ok ())

def canonical (j : Job) : ResultOf ByteArray :=
  match build j with
  | some file => .ok file
  | none => .error message

theorem written (s : State) (extra : Cache) (j : Job) (reserved : Bool) :
    result (write s extra j reserved) = canonical j := by
  rw [write,LinkDelta.finish_exact _ _ _ _ _ (build j)
    (LinkDelta.prepare_exact s.input (extra ++ s.cache.rows) j.source (layout j) (directory j))]
  unfold canonical
  cases build j <;> rfl

/-- If packing conflicts, an address overflows, or a retained field
would miss its slot, fall back to the canonical sparse writer. A
speculative failure cannot affect the next attempt. -/
def attempt (s : State) (extra : Cache) (j : Job) : Option (Update s) := do
  guard (ordinary j && possible j)
  let p := propose s.cache j
  let l := layout p
  guard (Pinned s.cache j l)
  guard (Supported p)
  (write s extra p true).toOption

def repair : LinkDelta.Repair Memo Edit := fun s e => do
  let j ← prepare e.request
  match attempt s e.extra j with
  | some u => return u
  | none => write s e.extra j false

variable {s : State} {j : Job} {extra : Cache} {flag : Bool} {u : Update s}

theorem produced (ok : write s extra j flag = .ok u) :
    build j = some u.file ∧ u.cache = memo s j extra flag := by
  have h := written s extra j flag
  rw [ok] at h
  have same : canonical j = .ok u.file := h.symm
  refine ⟨?_,(LinkDelta.finish_cache ok).1⟩
  unfold canonical at same
  cases h : build j <;> rw [h] at same
  · contradiction
  · exact congrArg some (Except.ok.inj same)

private theorem guarded {p : Prop} [Decidable p] {x} (ok : (guard p : Option Unit) = some x) : p := by
  by_cases good : p
  · exact good
  · simp [guard,good] at ok

private theorem made {α : Type} {e : Except String α} {x} (ok : e.toOption = some x) :
    e = .ok x := by
  cases e <;> simp [Except.toOption] at *
  assumption

theorem reserved (ok : attempt s extra j = some u) :
    write s extra (propose s.cache j) true = .ok u ∧
    Pinned s.cache j u.cache.placement ∧ Implements j u.cache.placement u.file ∧
    ∃ b, build j = some b := by
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,ready,_,pin,_,scope,wrote⟩ := ok
  obtain ⟨plain,can⟩ := (Bool.and_eq_true ..).mp (guarded ready)
  obtain ⟨built,remembered⟩ := produced (made wrote)
  refine ⟨made wrote,?_,?_,(possible_iff _).mp can⟩
  · rw [remembered]; exact guarded pin
  · rw [remembered]
    have noScript := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp plain).1).1
    exact unpad (Option.isNone_iff_eq_none.mp noScript)
      (implements (build_correct built) (guarded scope))

end LinkRetained

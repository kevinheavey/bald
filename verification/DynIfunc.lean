import DynApply

/-! Eager x86-64 indirect functions. Separate the decision to invoke a
resolver from the value it returns. Two sites calling the same function
need not get the same answer. -/
namespace Relr.Dynamic.Ifunc

open Elf Store

abbrev Exports := List (Symbol × Nat)
abbrev Returns := Nat → Nat → Nat

inductive Target where
  | relative (addend : Nat)
  | irelative (resolver : Nat)
  | named (ref : Symbol) (addend : Nat)
  deriving DecidableEq, Repr

structure Row where
  site : Nat
  target : Target
  deriving DecidableEq, Repr

inductive Route where
  | direct (address : Nat)
  | invoke (resolver : Nat)
  deriving DecidableEq, Repr

structure Plan where
  route : Route
  addend : Nat
  deriving DecidableEq, Repr

def dispatch (symbols : Exports) (bias : Nat) : Target → Option Plan
  | .relative a => some ⟨.direct (bias+a),0⟩
  | .irelative a => some ⟨.invoke ((bias+a) % 2^64),0⟩
  | .named ref a => do
    let winner ← search false (symbols.map Prod.fst) ref
    let entry ← symbols.find? (fun x => x.1 == winner)
    return ⟨if entry.2 == 10 then .invoke winner.addr else .direct winner.addr,a⟩

def Plan.value (returns : Returns) (site : Nat) (plan : Plan) :=
  let v := match plan.route with
    | .direct a => a
    | .invoke r => returns site r
  v + plan.addend

/-- The type belongs to the selected definition. The incoming reference
can be STT_FUNC even when its eventual definition is STT_GNU_IFUNC. -/
def Chosen (symbols : Exports) (bias : Nat) (t : Target) (plan : Plan) : Prop :=
  match t with
  | .relative a => plan = ⟨.direct (bias+a),0⟩
  | .irelative a => plan = ⟨.invoke ((bias+a) % 2^64),0⟩
  | .named ref a => ∃ s kind, (s,kind) ∈ symbols ∧ Selected (symbols.map Prod.fst) ref s ∧
      plan.addend = a ∧ ((kind = 10 ∧ plan.route = .invoke s.addr) ∨
        (kind ≠ 10 ∧ plan.route = .direct s.addr))

theorem dispatch_sound {symbols : Exports} {bias : Nat} {t : Target} {plan : Plan}
    (ok : dispatch symbols bias t = some plan) : Chosen symbols bias t plan := by
  cases t with
  | relative a => simpa [dispatch,Chosen,eq_comm] using ok
  | irelative a => simpa [dispatch,Chosen,eq_comm] using ok
  | named ref a =>
    unfold dispatch at ok
    cases w : search false (symbols.map Prod.fst) ref with
    | none => simp [w] at ok
    | some s =>
      cases h : symbols.find? (fun x => x.1 == s) with
      | none => simp [w,h] at ok
      | some pair =>
        obtain ⟨y,k⟩ := pair
        have same := List.find?_some h
        simp only [beq_iff_eq] at same
        subst y
        simp [w,h] at ok
        subst plan
        refine ⟨s,k,List.mem_of_find?_eq_some h,(selected_iff _ _ _ _).mp w,rfl,?_⟩
        by_cases e : k = 10 <;> simp [e]

/-- Materialize a known absolute value using the byte writer at bias zero. -/
def request (symbols : Exports) (bias : Nat) (returns : Returns) (row : Row) : Request :=
  let plan := dispatch symbols bias row.target
  ⟨row.site,.relative ((plan.map (Plan.value returns row.site)).getD 0)⟩

def checkRows (symbols : Exports) (bias : Nat) (returns : Returns) (m : File) (rows : List Row) :=
  rows.all (fun r => (dispatch symbols bias r.target).isSome) &&
    applies [] m (rows.map (request symbols bias returns))

def Effect (symbols : Exports) (bias : Nat) (returns : Returns) (row : Row) (v : Nat) : Prop :=
  ∃ plan, dispatch symbols bias row.target = some plan ∧ Chosen symbols bias row.target plan ∧
    v = ((match plan.route with
      | .direct a => a
      | .invoke r => returns row.site r) + plan.addend) % 2^64

/-- For any fixed resolver answers and any order of stores, every
requested word is updated once and no other byte changes. -/
theorem effects {symbols : Exports} {bias : Nat} {m : File} {rows : List Row}
    {returns : Returns} (ok : checkRows symbols bias returns m rows)
    {schedule : List Op}
    (pm : schedule.Perm ((rows.map (request symbols bias returns)).map Request.lower)) :
    (∀ r ∈ rows, (schedule.map Op.site).count r.site = 1 ∧
      Effect symbols bias returns r (peek 8 (schedule.foldl (step [] 0) m) r.site)) ∧
    (∀ p, (∀ r ∈ rows, p < r.site ∨ r.site + 8 ≤ p) → schedule.foldl (step [] 0) m p = m p) := by
  have safe := Bool.and_eq_true _ _ |>.mp ok
  have h := apply_sound safe.2 0 pm
  have empty : bindings [] (rows.map (request symbols bias returns)) = [] := by
    clear h ok safe pm
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      unfold bindings at *
      simp only [List.map_cons,List.filterMap_cons,request,Expr.ref,Option.bind_none,
        Option.map_none] at ih ⊢
      exact ih
  unfold relocate at h
  rw [empty] at h
  constructor
  · intro r hr
    obtain ⟨c,v⟩ := h.1 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    obtain ⟨plan,hw⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp safe.1 r hr)
    refine ⟨c,plan,hw,dispatch_sound hw,?_⟩
    simpa [Value,request,hw,Plan.value,bindings] using v
  · intro p hp
    apply h.2
    intro op ho
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
    exact hp r hr

end Relr.Dynamic.Ifunc

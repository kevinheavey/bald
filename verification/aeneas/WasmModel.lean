import WasmArrange
import WasmSelected

/-! Sets and maps that behave as Rust's do. The proofs about selection leave open what these are and only say what they have to do. This shows
that they can do it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun
namespace WasmModel

/-- Whether something in the list is equal. -/
def among {T : Type} (same : T → Result Bool) : List T → Result Bool
  | [] => ok false
  | y :: l => do
    let b ← same y
    if b then ok true else among same l

inductive Plain | plain

/-- A set is the list of its elements. -/
instance : Foreign Plain := ⟨Unit,Unit,fun _ => Unit,Unit,fun T _ _ => List T,Unit,Unit,Unit,Unit⟩

/-- Names have one hash, members offer nothing beyond what was loaded, and stub libraries want nothing. -/
instance : Calls Plain where
  function0 _ _ h := ok h
  function1 _ _ h := ok h
  function2 _ _ h := ok h
  function3 _ _ _ _ h := ok h
  function4 _ _ _ h := ok h
  function5 _ _ _ := fail .panic
  function6 _ f := ok (.Ok (),f)
  function7 _ _ h := ok h
  function8 := ok ()
  function9 _ _ _ := ok ()
  function10 _ s _ := ok (.Ok (),s)
  function11 s _ := ok (.Ok true,s)
  function12 _ _ := ok none
  function13 _ := ok 7#u64
  function14 _ w _ := ok w
  function15 stubs w _ := ok (stubs,w)
  function16 d z := match d with
    | .Serial l => ok ((l.find? fun e => decide (e.1 = z)).map (·.2))
    | _ => fail .panic
  function17 d z r := match d with
    | .Serial l => ok ((l.find? fun e => decide (e.1 = z)).map (·.2),.Serial ((z,r)::l))
    | _ => fail .panic
  function18 eq _ _ _ s x := do
    let b ← among (eq.partialEqInst.eq x) s
    if b then ok (false,s) else ok (true,x::s)
  function19 _ _ _ _ _ eq s x := among (eq.equivalent x) s
  function20 _ _ _ _ := ok true
  function21 := ok ()
  function22 _ _ _ _ _ eq m x := among (fun e => eq.equivalent x e.1) m
  function23 _ := ok []
  function24 _ _ _ _ _ _ s _ := ok (false,s)
  function25 n _ ids := ok (n,ids)

abbrev NameSet := hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global
def has (s : NameSet) (z : Str) : Prop := z ∈ (show List Str from s)

theorem among_exact {T : Type} [DecidableEq T] {same_ : T → Result Bool} {x : T} (eq : ∀ y, same_ y = ok (decide (x = y))) (l : List T) :
    among same_ l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => simp [among]
  | cons y l ih =>
    unfold among
    rw [eq,ih]
    by_cases h : x = y <;> simp [h]

/-- **The sets do what the proofs about COMDAT groups ask.** -/
theorem sets : WasmGroups.Sets has where
  insert := by
    intro s z b s' run
    have same_ : ∀ y : Str, (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq).partialEqInst.eq z y = ok (decide (z = y)) := fun y => by
      simp
    obtain ⟨found,find,run⟩ := bind_ok.mp run
    rw [among_exact same_] at find
    have found_ := same find
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · have := same run
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      have mem : has s z := by rw [yes] at found_; have := of_decide_eq_true found_; exact this
      exact ⟨by simp [mem],fun y => ⟨.inl,fun h => h.elim id fun e => e ▸ mem⟩⟩
    · have := same run
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      have mem : ¬has s z := by rw [Bool.not_eq_true] at no; rw [no] at found_; have := of_decide_eq_false found_; exact this
      exact ⟨by simp [mem],fun y => by unfold has; simp [or_comm]⟩

theorem fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z := by
  intro s z run
  have : s = [] := (same run).symm
  subst this
  exact List.not_mem_nil

/-- Nothing is in an empty set. -/
theorem unrejected : WasmGroups.Unrejected (show List String from []) := by
  intro z b run
  exact (same run).symm

/-- The definitions as the look-ups see them. -/
def look (d : bald_wasm_definitions.definitions.Definitions) (z : Str) : Option WasmWinner.Row := match d with
  | .Serial l => ((l.find? fun e => decide (e.1 = z)).map (·.2)).map WasmWinner.row
  | _ => none

theorem lookup : WasmWinner.Lookup look where
  get := by
    intro d z o run
    cases d with
    | Serial l => cases same run; rfl
    | Sharded _ => cases failed run
    | Interned _ _ => cases failed run
  insert := by
    intro d z r o d' run
    cases d with
    | Serial l =>
      have := same run
      simp only [Prod.mk.injEq] at this
      obtain ⟨_,rfl⟩ := this
      funext y
      unfold look
      by_cases e : y = z
      · subst e; simp
      · simp [e,Ne.symm e]
    | Sharded _ => cases failed run
    | Interned _ _ => cases failed run

#print axioms sets
#print axioms lookup
end WasmModel

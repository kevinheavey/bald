import WasmArrange
import WasmSelected
import WasmDirect
import WasmFollow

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
instance : Foreign Plain := ⟨Unit,Unit,fun _ => Unit,fun T _ _ => List T,Unit,Unit,Unit,Unit⟩

/-- A name with its definition, if it has one. -/
def entry (x : alloc.borrow.Cow Str String × Option (Str × (Std.Usize × Std.Usize))) : Option (Str × (Std.Usize × Std.Usize)) :=
  match (alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString x.1).match,x.2 with
    | .ok z,some e => some (z,e.2)
    | _,_ => none

/-- What the names with these numbers have in a table. -/
def entries (values : List (alloc.borrow.Cow Str String)) (slots : List (Option (Str × (Std.Usize × Std.Usize)))) : List (Str × (Std.Usize × Std.Usize)) :=
  (values.zip slots).filterMap entry

/-- A map of definitions as a list. -/
def flat (d : bald_wasm_definitions.definitions.Definitions) : List (Str × (Std.Usize × Std.Usize)) := match d with
  | .Serial l => l
  | .Sharded _ => []
  | .Interned n slots => entries n.values.val slots.val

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
  function14 w _ := ok w
  function15 stubs w _ := ok (stubs,w)
  function16 d z r := match (flat d).find? fun e => decide (e.1 = z) with
    | none => ok (none,fun _ => .Serial ((z,r)::flat d))
    | some old => ok (some old.2,fun new => .Serial ((z,new.getD old.2)::flat d))
  function17 d z := ok (((flat d).find? fun e => decide (e.1 = z)).map (·.2))
  function18 d z r := ok (((flat d).find? fun e => decide (e.1 = z)).map (·.2),.Serial ((z,r)::flat d))
  function19 _ := ok []
  function20 eq _ _ _ s x := do
    let b ← among (eq.partialEqInst.eq x) s
    if b then ok (false,s) else ok (true,x::s)
  function21 _ _ _ _ _ eq s x := among (eq.equivalent x) s
  function22 _ _ _ _ := ok true
  function23 := ok ()
  function24 _ _ _ _ _ eq m x := among (fun e => eq.equivalent x e.1) m
  function25 _ := ok []
  function26 _ _ _ _ _ _ s _ := ok (false,s)
  function27 n _ ids := ok (n,ids)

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
def look (d : bald_wasm_definitions.definitions.Definitions) (z : Str) : Option WasmWinner.Row := (((flat d).find? fun e => decide (e.1 = z)).map (·.2)).map WasmWinner.row

theorem look_put (d : bald_wasm_definitions.definitions.Definitions) (z : Str) (r : Std.Usize × Std.Usize) :
    look (.Serial ((z,r)::flat d)) = fun y => if y = z then some (WasmWinner.row r) else look d y := by
  funext y
  unfold look
  by_cases e : y = z
  · subst e; simp [flat]
  · simp [flat,e,Ne.symm e]

theorem lookup : WasmWinner.Lookup look where
  get := by intro d z o run; cases same run; rfl
  insert := by
    intro d z r o d' run
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl⟩ := this
    exact look_put d z r

theorem meets : WasmDirect.Meets look where
  meet := by
    intro d z r o back run
    change (match (flat d).find? fun e => decide (e.1 = z) with
      | none => ok (none,fun _ => bald_wasm_definitions.definitions.Definitions.Serial ((z,r)::flat d))
      | some old => ok (some old.2,fun new => .Serial ((z,new.getD old.2)::flat d))) = ok (o,back) at run
    split at run <;> rename_i h
    · have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      exact ⟨by simp [look,h],fun _ => look_put d z r,fun _ _ h => by cases h⟩
    · have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      refine ⟨by simp [look,h],?_,fun _ new _ => look_put d z new⟩
      intro h; cases h

theorem returned {α : Type} {r : Result α} {x : α} (h : r.match = .ok x) : r = ok x := by
  cases r using Result.cases with
  | ret y => rw [show (ok y : Result α).match = .ok y from Result.match.ok] at h; cases h; rfl
  | vis e k => rw [Result.match.vis] at h; cases h
  | div => rw [Result.match.div] at h; cases h

theorem entry_of {c : alloc.borrow.Cow Str String} {s} {e : Str × (Std.Usize × Std.Usize)} (h : entry (c,s) = some e) : ∃ x, s = some x ∧ WasmNamed.Reads c e.1 := by
  unfold entry at h
  cases read : (alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString c).match with
  | ok z =>
    cases s with
    | none => simp [read] at h
    | some x => simp [read] at h; subst h; exact ⟨x,rfl,returned read⟩
  | vis _ _ => simp [read] at h
  | div => simp [read] at h

/-- A name at a place of the list. -/
def At (values : List (alloc.borrow.Cow Str String)) (i : Nat) (z : Str) : Prop := ∃ c, values[i]? = some c ∧ WasmNamed.Reads c z

theorem entries_mem {values slots} {e : Str × (Std.Usize × Std.Usize)} (m : e ∈ entries values slots) : ∃ i, At values i e.1 := by
  obtain ⟨⟨c,s⟩,mx,h⟩ := List.mem_filterMap.mp m
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.of_mem_zip mx).1
  exact ⟨i,c,hi,(entry_of h).choose_spec.2⟩

theorem entries_at : ∀ {values slots} {id : Nat} {z : Str}, (∀ i j y, At values i y → At values j y → i = j) → At values id z →
    ((entries values slots).find? fun e => decide (e.1 = z)).map (·.2) = (slots[id]?).join.map (·.2) := by
  intro values
  induction values with
  | nil => intro slots id z _ ⟨_,h,_⟩; simp at h
  | cons v vs ih =>
    intro slots id z one here
    cases slots with
    | nil => simp [entries]
    | cons s ss =>
      have later : ∀ i j y, At vs i y → At vs j y → i = j := fun i j y a b => Nat.succ.inj (one (i+1) (j+1) y a b)
      cases id with
      | zero =>
        obtain ⟨c,hc,read⟩ := here
        cases hc
        have none_ : (entries vs ss).find? (fun e => decide (e.1 = z)) = none := by
          rw [List.find?_eq_none]
          intro e m k
          obtain ⟨i,h⟩ := entries_mem m
          rw [of_decide_eq_true k] at h
          exact absurd (one 0 (i+1) z ⟨v,rfl,read⟩ h) (by omega)
        unfold WasmNamed.Reads at read
        cases s with
        | none => simpa [entries,entry,read] using none_
        | some e => simp [entries,entry,read]
      | succ id =>
        have rest := ih (slots := ss) (id := id) later here
        have skip : ((entries (v::vs) (s::ss)).find? fun e => decide (e.1 = z)) = (entries vs ss).find? fun e => decide (e.1 = z) := by
          unfold entries
          rw [List.zip_cons_cons,List.filterMap_cons]
          split
          · rfl
          · rename_i e he
            rw [List.find?_cons_of_neg]
            intro k
            have read := (entry_of he).choose_spec.2
            rw [of_decide_eq_true k] at read
            exact absurd (one 0 (id+1) z ⟨v,rfl,read⟩ here) (by omega)
        rw [skip,rest]; rfl

theorem numbered : WasmFollow.Numbered look := by
  intro n slots id z made spells
  have := entries_at (values := n.values.val) (slots := slots.val) (fun i j y a b => made.distinct i j y a b) spells
  show ((((entries n.values.val slots.val).find? fun e => decide (e.1 = z)).map (·.2)).map WasmWinner.row) = _
  rw [this]
  unfold WasmWinner.winnerOf
  rw [Option.map_map]; rfl

#print axioms sets
#print axioms lookup
#print axioms meets
#print axioms numbered
end WasmModel

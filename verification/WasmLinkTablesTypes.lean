import Std.Data.HashMap
import WasmLinkTablesItems

/-! Input files each have their own list of function types. The output has
one list without repeats, and each input index becomes an index in it. -/
namespace WasmLink.Tables
open CoreLink

/-- The output types so far, and where each of them is. -/
structure Interned where
  types : Array FuncType := #[]
  index : Std.HashMap FuncType Nat := {}

def Interned.Valid (s : Interned) : Prop := ∀ (t : FuncType) (i : Nat), s.index[t]? = some i ↔ s.types[i]? = some t

/-- `t` keeps every type of `s` where it was. -/
def Interned.Keeps (s t : Interned) : Prop := ∀ (i : Nat) (type : FuncType), s.types[i]? = some type → t.types[i]? = some type

def intern (s : Interned) (t : FuncType) : Interned × Nat :=
  match s.index[t]? with
  | some i => (s, i)
  | none => (⟨s.types.push t, s.index.insert t s.types.size⟩, s.types.size)

theorem intern_exact (s : Interned) (t : FuncType) (h : s.Valid) :
    (intern s t).1.Valid ∧ s.Keeps (intern s t).1 ∧ (intern s t).1.types[(intern s t).2]? = some t := by
  unfold intern
  split
  next i found => exact ⟨h, fun _ _ k => k, (h t i).mp found⟩
  next absent =>
    refine ⟨fun u i => ?_, fun i u k => ?_, by simp⟩
    · have new := h t
      have old := h u i
      simp only [absent, reduceCtorEq, false_iff] at new
      simp only [Std.HashMap.getElem?_insert, Array.getElem?_push, beq_iff_eq]
      by_cases e : t = u
      · subst e
        simp only [ite_true, Option.some.injEq]
        constructor
        · rintro rfl; simp
        · split
          · intro _; omega
          · intro k; exact absurd k (new i)
      · simp only [e, ite_false, old]
        split
        next last => subst last; simp [e]
        next => rfl
    · have := (Array.getElem?_eq_some_iff.mp k).1
      simp only [Array.getElem?_push]
      split
      · omega
      · exact k

/-- Replace the indices of types inside a value type. A file's type can
refer only to the types before it, which already have their new places. -/
def renameValue (places : Array Nat) : ValType → Result ValType
  | .ref nullable heap =>
    if heap < 0 then .ok (.ref nullable heap)
    else match places[heap.toNat]? with
      | some i => .ok (.ref nullable i)
      | none => .error s!"type refers to type {heap}, which does not stand before it"
  | t => .ok t

def rename (places : Array Nat) (t : FuncType) : Result FuncType := do
  return ⟨← t.params.mapM (renameValue places), ← t.results.mapM (renameValue places)⟩

theorem renameValue_more (h : renameValue places v = .ok w) : renameValue (places.push n) v = .ok w := by
  cases v with
  | ref nullable heap =>
    simp only [renameValue] at h ⊢
    split at h
    next k => rw [ite_eq_left k]; exact h
    next k =>
      rw [ite_eq_right k]
      split at h
      next i found =>
        have := (Array.getElem?_eq_some_iff.mp found).1
        rw [Array.getElem?_push, ite_eq_right (by omega), found]; exact h
      next => cases h
  | _ => exact h

theorem renameValues_more (vs : List ValType) (ws : List ValType) (h : vs.mapM (renameValue places) = .ok ws) :
    vs.mapM (renameValue (places.push n)) = .ok ws := by
  induction vs generalizing ws with
  | nil => exact h
  | cons v vs ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    split at h
    next => cases h
    next w first =>
      rw [renameValue_more first]
      dsimp only
      split at h
      next => cases h
      next rest others => rw [ih rest others]; exact h

theorem rename_more (h : rename places t = .ok u) : rename (places.push n) t = .ok u := by
  unfold rename at h ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  split at h
  next => cases h
  next params first =>
    split at h
    next => cases h
    next results second => rw [renameValues_more _ _ first, renameValues_more _ _ second]; exact h

/-- Add the types of one file and return the new place of each. -/
def mergeFile (s : Interned) (places : Array Nat) : List FuncType → Result (Interned × Array Nat)
  | [] => .ok (s, places)
  | t :: ts => do
    let (s, i) := intern s (← rename places t)
    mergeFile s (places.push i) ts

/-- Each type of a file stands in the output, at its new place and with
the types that it mentions at theirs. -/
def Placed (types : Array FuncType) (places : Array Nat) (file : List FuncType) : Prop :=
  places.size = file.length ∧
  ∀ (i : Nat) (t : FuncType), file[i]? = some t →
    ∃ (k : Nat) (u : FuncType), places[i]? = some k ∧ rename places t = .ok u ∧ types[k]? = some u

theorem mergeFile_exact (ts before : List FuncType) (s : Interned) (h : s.Valid)
    (placed : Placed s.types places before) (r : mergeFile s places ts = .ok (t, out)) :
    t.Valid ∧ s.Keeps t ∧ Placed t.types out (before ++ ts) := by
  induction ts generalizing s places before with
  | nil =>
    cases r
    exact ⟨h, fun _ _ k => k, by simpa using placed⟩
  | cons type ts ih =>
    simp only [mergeFile, Bind.bind, Except.bind] at r
    split at r
    next => cases r
    next u renamed =>
      obtain ⟨valid, keeps, stands⟩ := intern_exact s u h
      have next : Placed (intern s u).1.types (places.push (intern s u).2) (before ++ [type]) := by
        refine ⟨by simp [placed.1], fun i t k => ?_⟩
        by_cases last : i = before.length
        · subst last
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at k
          subst k
          exact ⟨_, u, by simp [← placed.1], rename_more renamed, stands⟩
        · have inside : i < before.length := by
            have := (List.getElem?_eq_some_iff.mp k).1
            simp at this; omega
          rw [List.getElem?_append_left inside] at k
          obtain ⟨k, v, place, same, there⟩ := placed.2 i t k
          refine ⟨k, v, ?_, rename_more same, keeps _ _ there⟩
          rw [Array.getElem?_push, ite_eq_right (by rw [placed.1]; exact last), place]
      obtain ⟨valid, more, all⟩ := ih (before ++ [type]) _ valid next r
      exact ⟨valid, fun i t k => more i t (keeps i t k), by simpa using all⟩

/-- `p` holds for the entries of two lists in turn, which are equally long. -/
def Each (p : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => p a b ∧ Each p as bs
  | _, _ => False

/-- Merge the types of every file, in order. The result has the output's
types and the new place of each input type. -/
def mergeFiles (s : Interned) : List (Array FuncType) → Result (Interned × List (Array Nat))
  | [] => .ok (s, [])
  | file :: files => do
    let (s, places) ← mergeFile s #[] file.toList
    let (s, rest) ← mergeFiles s files
    return (s, places :: rest)

def mergeTypes (files : List (Array FuncType)) : Result (Array FuncType × List (Array Nat)) := do
  let (s, places) ← mergeFiles {} files
  return (s.types, places)

theorem mergeFiles_exact (files : List (Array FuncType)) (s : Interned) (h : s.Valid)
    (r : mergeFiles s files = .ok (t, places)) :
    t.Valid ∧ s.Keeps t ∧ Each (fun file out => Placed t.types out file.toList) files places := by
  induction files generalizing s places with
  | nil => cases r; exact ⟨h, fun _ _ k => k, trivial⟩
  | cons file files ih =>
    simp only [mergeFiles, Bind.bind, Except.bind, Pure.pure, Except.pure] at r
    split at r
    next => cases r
    next first one =>
      split at r
      next => cases r
      next second rest =>
        cases r
        obtain ⟨valid, keeps, placed⟩ := mergeFile_exact file.toList [] s h ⟨rfl, by simp⟩ one
        obtain ⟨valid, more, others⟩ := ih first.1 valid rest
        refine ⟨valid, fun i t k => more i t (keeps i t k), ⟨placed.1, fun i t k => ?_⟩, others⟩
        obtain ⟨k, u, place, same, there⟩ := placed.2 i t k
        exact ⟨k, u, place, same, more _ _ there⟩

/-- Every input type is in the output where its new index says. No type is
there twice, so equal types get equal indices, as `call_indirect` needs. -/
theorem mergeTypes_exact (h : mergeTypes files = .ok (types, places)) :
    Each (fun file out => Placed types out file.toList) files places ∧
    ∀ (i j : Nat) (t : FuncType), types[i]? = some t → types[j]? = some t → i = j := by
  simp only [mergeTypes, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  next => cases h
  next r merged =>
    cases h
    obtain ⟨valid, -, placed⟩ := mergeFiles_exact files {} (by intro t i; simp) merged
    refine ⟨placed, fun i j t a b => ?_⟩
    have := (valid t i).mpr a
    rw [(valid t j).mpr b] at this
    exact (Option.some.inj this).symm

end WasmLink.Tables

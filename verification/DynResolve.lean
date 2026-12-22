import DynVersion

/-!
Eager x86-64 ordinary symbol resolution. Each DSO contributes its
active hash chains, in physical lookup order. Equal spellings in one
DSO compete before visibility and weak-binding checks.
-/
namespace Relr.Dynamic

structure Symbol where
  owner : NameBytes
  name : NameBytes
  addr : Nat
  defined : Bool
  weak : Bool
  visibility : Nat
  versionName : Option NameBytes
  hiddenVersion : Bool
  legacy : Bool := false
  noVersions : Bool := false
  symbolic : Bool := false
  bindLocal : Bool := false
  unique : Bool := false
  deriving DecidableEq, Repr

/-- glibc's resolve_map treats a zero version hash as no request.
For definitions, hiddenVersion comes from VERSYM. For imports it comes
from the high bit of Vernaux.vna_other. Only the latter hides a request. -/
def requestedVersion (ref : Symbol) :=
  ref.versionName.filter (fun n => VersionTable.hash n != 0)

def immediate (owner : NameBytes) (ref s : Symbol) : Bool :=
  s.owner == owner && s.name == ref.name && s.defined &&
    match requestedVersion ref with
    | none => s.noVersions || s.versionName.isNone || s.legacy
    | some n => s.noVersions || s.versionName == some n

def deferred (owner : NameBytes) (ref s : Symbol) : Bool :=
  s.owner == owner && s.name == ref.name && s.defined && !s.noVersions && !s.hiddenVersion &&
    match requestedVersion ref with
    | none => s.versionName.isSome && !s.legacy
    | some _ => s.versionName.isNone && (ref.defined || !ref.hiddenVersion)

def Immediate (owner : NameBytes) (ref s : Symbol) : Prop :=
  s.owner = owner ∧ s.name = ref.name ∧ s.defined = true ∧
  (s.noVersions = true ∨
    match requestedVersion ref with
    | none => s.versionName = none ∨ s.legacy = true
    | some n => s.versionName = some n)

def Deferred (owner : NameBytes) (ref s : Symbol) : Prop :=
  s.owner = owner ∧ s.name = ref.name ∧ s.defined = true ∧
    s.noVersions = false ∧ s.hiddenVersion = false ∧
    match requestedVersion ref with
    | none => s.versionName ≠ none ∧ s.legacy = false
    | some _ => s.versionName = none ∧ (ref.defined = true ∨ ref.hiddenVersion = false)

theorem immediate_iff (owner : NameBytes) (ref s : Symbol) :
    immediate owner ref s = true ↔ Immediate owner ref s := by
  cases h : requestedVersion ref <;> simp [immediate, Immediate, h, and_assoc, or_assoc]

theorem deferred_iff (owner : NameBytes) (ref s : Symbol) :
    deferred owner ref s = true ↔ Deferred owner ref s := by
  cases h : requestedVersion ref <;> cases k : s.versionName <;>
    simp [deferred, Deferred, h, k, and_assoc]

def pick (scope : List Symbol) (ref : Symbol) (owner : NameBytes) : Option Symbol :=
  match scope.find? (immediate owner ref) with
  | some s => some s
  | none =>
    match scope.filter (deferred owner ref) with
    | [s] => some s
    | _ => none

/-- An immediate match stops the chain. A fallback must occupy the
only matching position, including in a list with repeated equal rows. -/
def ObjectWinner (scope : List Symbol) (ref : Symbol) (owner : NameBytes) (s : Symbol) : Prop :=
  (Immediate owner ref s ∧ ∃ before after, scope = before ++ s :: after ∧
      ∀ t ∈ before, ¬ Immediate owner ref t) ∨
  ((∀ t ∈ scope, ¬ Immediate owner ref t) ∧ Deferred owner ref s ∧
    ∃ before after, scope = before ++ s :: after ∧
      (∀ t ∈ before, ¬ Deferred owner ref t) ∧ (∀ t ∈ after, ¬ Deferred owner ref t))

private theorem singleton {α : Type} (p : α → Bool) (xs : List α) (s : α) :
    xs.filter p = [s] ↔ p s = true ∧ ∃ before after, xs = before ++ s :: after ∧
      (∀ t ∈ before, ¬ p t = true) ∧ (∀ t ∈ after, ¬ p t = true) := by
  constructor
  · induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · rename_i hit
        intro eq
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        exact ⟨hit,[],xs,rfl,by simp, List.filter_eq_nil_iff.mp tail⟩
      · rename_i miss
        intro eq
        obtain ⟨hit,a,b,rfl,pre,post⟩ := ih eq
        exact ⟨hit,x::a,b,rfl,List.forall_mem_cons.mpr ⟨miss,pre⟩,post⟩
  · rintro ⟨hit,a,b,rfl,pre,post⟩
    simp [List.filter_append, List.filter_eq_nil_iff.mpr pre,
      List.filter_eq_nil_iff.mpr post, hit]

theorem object_iff (scope : List Symbol) (ref : Symbol) (owner : NameBytes) (s : Symbol) :
    pick scope ref owner = some s ↔ ObjectWinner scope ref owner s := by
  have direct := List.find?_eq_some_iff_append (xs := scope) (p := immediate owner ref) (b := s)
  simp only [immediate_iff, Bool.not_eq_true', ← Bool.not_eq_true, immediate_iff] at direct
  have fallback := singleton (deferred owner ref) scope s
  simp only [deferred_iff] at fallback
  have miss := List.find?_eq_none (l := scope) (p := immediate owner ref)
  simp only [immediate_iff] at miss
  rw [ObjectWinner, ← direct, ← fallback, ← miss]
  unfold pick
  cases scope.find? (immediate owner ref) with
  | some t => simp
  | none =>
    cases scope.filter (deferred owner ref) with
    | nil => simp
    | cons a xs => cases xs <;> simp

def externalRow (s : Symbol) : Bool :=
  !s.bindLocal && (s.visibility == 0 || s.visibility == 3)

def provider (scope : List Symbol) (ref : Symbol) (owner : NameBytes) : Option Symbol :=
  (pick scope ref owner).filter externalRow

/-- DF_SYMBOLIC and DT_SYMBOLIC put the requester's file first. -/
def owners (scope : List Symbol) (ref : Symbol) : List NameBytes :=
  let order := (scope.filter (fun s => s.name == ref.name)).map Symbol.owner
  let regular := order.eraseDups
  if ref.symbolic then ref.owner :: regular.erase ref.owner else regular

def candidates (scope : List Symbol) (ref : Symbol) :=
  (owners scope ref).filterMap (provider scope ref)

def search (dynamicWeak : Bool) (scope : List Symbol) (ref : Symbol) : Option Symbol :=
  let rows := candidates scope ref
  if dynamicWeak then (rows.find? (fun s => !s.weak)).or rows.head? else rows.head?

def SelectedWith (dynamicWeak : Bool) (scope : List Symbol) (ref s : Symbol) : Prop :=
  let rows := candidates scope ref
  (rows.head? = some s ∧ (dynamicWeak = false ∨ ∀ t ∈ rows, t.weak = true)) ∨
  (dynamicWeak = true ∧ s.weak = false ∧
    ∃ before after, rows = before ++ s :: after ∧ ∀ t ∈ before, t.weak = true)

abbrev Selected := SelectedWith false

theorem selected_iff (dw : Bool) (scope : List Symbol) (ref s : Symbol) :
    search dw scope ref = some s ↔ SelectedWith dw scope ref s := by
  let rows := candidates scope ref
  have hit := List.find?_eq_some_iff_append (xs := rows) (p := fun s => !s.weak) (b := s)
  have miss := List.find?_eq_none (l := rows) (p := fun s => !s.weak)
  simp only [Bool.not_eq_true', Bool.not_not, Bool.not_eq_false] at hit miss
  cases dw with
  | false => simp [search, SelectedWith]
  | true =>
    simp only [search, SelectedWith, ite_true, Bool.true_eq_false, false_or, true_and]
    change ((rows.find? (fun s => !s.weak)).or rows.head? = some s) ↔ _
    rw [← hit, ← miss]
    cases rows.find? (fun s => !s.weak) <;> simp
    rfl

def resolveWith (dw : Bool) (scope : List Symbol) (ref : Symbol) : Option Nat :=
  if ref.bindLocal || ref.visibility != 0 then
    if ref.defined && ref.visibility ≤ 3 then some ref.addr else none
  else
    match search dw scope ref with
    | some s => some s.addr
    | none => if ref.weak then some 0 else none

abbrev resolve := resolveWith false

def ResolvedWith (dw : Bool) (scope : List Symbol) (ref : Symbol) (v : Nat) : Prop :=
  ((ref.bindLocal = true ∨ ref.visibility ≠ 0) ∧
    ref.defined = true ∧ ref.visibility ≤ 3 ∧ v = ref.addr) ∨
  (ref.bindLocal = false ∧ ref.visibility = 0 ∧
    ((∃ s, SelectedWith dw scope ref s ∧ v = s.addr) ∨
      (ref.weak = true ∧ v = 0 ∧ ∀ s, ¬ SelectedWith dw scope ref s)))

abbrev Resolved := ResolvedWith false

theorem resolveWith_iff (dw : Bool) (scope : List Symbol) (ref : Symbol) (v : Nat) :
    resolveWith dw scope ref = some v ↔ ResolvedWith dw scope ref v := by
  simp only [resolveWith, ResolvedWith, ← selected_iff, Bool.or_eq_true,
    bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : ref.bindLocal = true ∨ ref.visibility ≠ 0
  · have he : ¬ (ref.bindLocal = false ∧ ref.visibility = 0) := by
      rintro ⟨a,b⟩
      simp [a,b] at h
    simp only [h, ite_true, true_and, ← and_assoc, he, false_and, or_false]
    split
    · rename_i admit; simp [admit.1,admit.2]; exact eq_comm
    · rename_i fail; simp only [fail,false_and]; simp
  · obtain ⟨a,b⟩ := not_or.mp h
    have vis := Decidable.byContradiction b
    simp only [a, vis, ne_eq, not_true_eq_false,
      true_and]
    cases search dw scope ref with
    | some s => simp; exact eq_comm
    | none => cases ref.weak <;> simp; exact eq_comm

theorem resolve_iff (scope : List Symbol) (ref : Symbol) (v : Nat) :
    resolve scope ref = some v ↔ Resolved scope ref v := resolveWith_iff false scope ref v

theorem hash_priority {owner : NameBytes} {s ref : Symbol} {before after : List Symbol}
    (matchRow : Immediate owner ref s) (prior : ∀ t ∈ before, ¬ Immediate owner ref t) :
    pick (before ++ s :: after) ref owner = some s :=
  (object_iff _ _ _ _).mpr (.inl ⟨matchRow,before,after,rfl,prior⟩)

theorem fallback_unique {scope : List Symbol} {ref s : Symbol} {owner : NameBytes}
    (miss : ∀ t ∈ scope, ¬ Immediate owner ref t) :
    pick scope ref owner = some s ↔ scope.filter (deferred owner ref) = [s] := by
  rw [object_iff, singleton]
  simp only [ObjectWinner, deferred_iff]
  constructor
  · rintro (⟨hit,a,b,rfl,_⟩ | h)
    · exact False.elim (miss s (by simp) hit)
    · exact h.2
  · exact fun h => .inr ⟨miss,h⟩

theorem selected_object_with (dw : Bool) (scope : List Symbol) (ref s : Symbol) (h : SelectedWith dw scope ref s) :
    ∃ owner, pick scope ref owner = some s ∧ externalRow s := by
  have mem : s ∈ candidates scope ref := by
    rcases h with ⟨head,_⟩ | ⟨_,_,before,after,eq,_⟩
    · obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp head
      rw [eq]; simp
    · rw [eq]; simp
  obtain ⟨owner,_,found⟩ := List.mem_filterMap.mp mem
  have choice : pick scope ref owner = some s ∧ externalRow s := by
    unfold provider at found
    cases attempt : pick scope ref owner with
    | none => simp [attempt] at found
    | some t =>
      cases vis : externalRow t <;> simp [attempt, Option.filter, vis] at found
      subst t
      exact ⟨rfl,vis⟩
  exact ⟨owner,choice⟩

theorem selected_visible_with (dw : Bool) (scope : List Symbol) (ref s : Symbol) (h : SelectedWith dw scope ref s) :
    s ∈ scope ∧ s.name = ref.name ∧ s.defined = true ∧
    (s.visibility = 0 ∨ s.visibility = 3) ∧ s.bindLocal = false := by
  obtain ⟨owner,picked,vis⟩ := selected_object_with dw scope ref s h
  simp [externalRow] at vis
  rcases (object_iff _ _ _ _).mp picked with ⟨hit,a,b,rfl,_⟩ | ⟨_,hit,a,b,rfl,_⟩ <;>
    exact ⟨by simp,hit.2.1,hit.2.2.1,vis.2,vis.1⟩

theorem selected_visible (scope : List Symbol) (ref s : Symbol) (h : Selected scope ref s) :
    s ∈ scope ∧ s.name = ref.name ∧ s.defined = true ∧
    (s.visibility = 0 ∨ s.visibility = 3) ∧ s.bindLocal = false :=
  selected_visible_with false scope ref s h

theorem preempted {scope : List Symbol} {ref s : Symbol}
    (vis : ref.visibility = 0) (ext : ref.bindLocal = false) (choice : Selected scope ref s) :
    resolve scope ref = some s.addr :=
  (resolve_iff _ _ _).mpr (.inr ⟨ext,vis,.inl ⟨s,choice,rfl⟩⟩)

theorem missing_import {scope : List Symbol} {ref : Symbol}
    (vis : ref.visibility = 0) (ext : ref.bindLocal = false)
    (miss : search false scope ref = none) :
    resolve scope ref = if ref.weak then some 0 else none := by
  simp [resolve,resolveWith,vis,ext,miss]

theorem binds_locally (scope : List Symbol) {ref : Symbol} (defn : ref.defined)
    (localRow : ref.bindLocal = true ∨ ref.visibility ≠ 0) (valid : ref.visibility ≤ 3) :
    resolve scope ref = some ref.addr :=
  (resolve_iff _ _ _).mpr (.inl ⟨localRow,defn,valid,rfl⟩)


private theorem first_provider {α β : Type} (f : α → Option β) (xs : List α) (s : β) :
    (xs.filterMap f).head? = some s ↔ ∃ a before after, xs = before ++ a :: after ∧
      f a = some s ∧ ∀ t ∈ before, f t = none := by
  constructor
  · induction xs with
    | nil => simp
    | cons x xs ih =>
      cases e : f x with
      | none =>
        rw [List.filterMap_cons, e]
        intro h
        obtain ⟨a,b,c,rfl,sel,pre⟩ := ih h
        exact ⟨a,x::b,c,rfl,sel,List.forall_mem_cons.mpr ⟨e,pre⟩⟩
      | some y =>
        simp only [List.filterMap_cons,e,List.head?_cons,Option.some.injEq]
        intro eq
        exact ⟨x,[],xs,rfl,by rw [e,eq],by simp⟩
  · rintro ⟨a,b,c,rfl,sel,pre⟩
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr pre,List.filterMap_cons,sel]
    rfl

def Offers (scope : List Symbol) (ref : Symbol) (owner : NameBytes) (s : Symbol) :=
  ObjectWinner scope ref owner s ∧ s.bindLocal = false ∧ (s.visibility = 0 ∨ s.visibility = 3)

theorem provider_iff (scope : List Symbol) (ref : Symbol) (owner : NameBytes) (s : Symbol) :
    provider scope ref owner = some s ↔ Offers scope ref owner s := by
  unfold provider Offers
  rw [← object_iff]
  cases pick scope ref owner with
  | none => simp
  | some t =>
    by_cases vis : externalRow t = true
    · simp only [Option.filter,vis,ite_true,Option.some.injEq]
      simp [externalRow] at vis
      exact ⟨by rintro rfl; exact ⟨rfl,vis⟩, And.left⟩
    · simp only [Option.filter,vis,ite_false,reduceCtorEq,Option.some.injEq,false_iff]
      rintro ⟨rfl,h⟩
      exact vis (by simpa [externalRow] using h)

/-- Each candidate must win within its own hash chain first. The first
object that offers such an external definition supplies the address. -/
theorem selected_objects (scope : List Symbol) (ref s : Symbol) :
    Selected scope ref s ↔ ∃ owner before after,
      owners scope ref = before ++ owner :: after ∧ Offers scope ref owner s ∧
      ∀ prior ∈ before, ∀ t, ¬ Offers scope ref prior t := by
  have noneOffered (o : NameBytes) :
      provider scope ref o = none ↔ ∀ t, ¬ Offers scope ref o t := by
    simp only [← provider_iff]
    cases provider scope ref o <;> simp
  simp only [Selected,SelectedWith,Bool.false_eq_true,true_or,and_true,
    false_and,or_false,candidates,first_provider,provider_iff,noneOffered]

/-- A symbolic object that can satisfy its own lookup wins before
the first global candidate in ordinary weak-binding mode. -/
theorem symbolic_priority (scope : List Symbol) (ref s : Symbol)
    (first : ref.symbolic = true) (self : Offers scope ref ref.owner s) :
    Selected scope ref s := by
  apply (selected_objects _ _ _).mpr
  unfold owners
  simp only [first, ite_true]
  exact ⟨ref.owner,[],_,rfl,self,by simp⟩

namespace ResolveExamples

private def ref : Symbol := {
  owner := [1], name := [102], addr := 0, defined := false, weak := false,
  visibility := 0, versionName := none, hiddenVersion := false }
private def weak : Symbol := { ref with owner := [2], addr := 100, defined := true, weak := true }
private def strong : Symbol := { weak with owner := [3], addr := 200, weak := false }
private def old : Symbol :=
  { strong with versionName := some [1], hiddenVersion := true, legacy := true }
private def current : Symbol := { strong with addr := 300, versionName := some [2] }
private def target : Symbol := { ref with versionName := some [2] }
private def hidden : Symbol := { target with hiddenVersion := true }

example : resolve [weak,strong] ref = some 100 := by decide
example : resolveWith true [weak,strong] ref = some 200 := by decide
example : resolveWith true [weak] ref = some 100 := by decide
example : resolve [strong,weak] weak = some 200 := by decide
example : resolve [strong,weak] { weak with symbolic := true } = some 100 := by decide
example : resolve [weak,strong] strong = some 100 := by decide
example : resolve [weak] { strong with visibility := 3 } = some 200 := by decide
example : resolve [weak] { strong with bindLocal := true } = some 200 := by decide
example : resolve [{ weak with visibility := 2 },{ strong with visibility := 3 }] ref =
    some 200 := by decide
example : resolve [{ weak with visibility := 1 }] ref = none := by decide
example : resolve [] { ref with weak := true } = some 0 := by decide
example : resolve [] ref = none := by decide
example : resolve [] { ref with visibility := 3, weak := true } = none := by decide
example : resolve [old,current] target = some 300 := by decide
example : resolve [current,old] { ref with versionName := some [1] } = some 200 := by decide
example : resolve [current,old] ref = some 200 := by decide
example : resolve [old,current] ref = some 200 := by decide
example : resolve [current,{ old with legacy := false }] ref = some 300 := by decide
example : resolve [current,{ old with owner := [4] }] ref = some 300 := by decide
example : resolve [old] target = none := by decide
example : resolve [weak,current] target = some 100 := by decide
example : resolve [strong,current] target = some 300 := by decide
example : resolve [current,strong] target = some 300 := by decide
example : resolve [weak,current] hidden = some 300 := by decide
example : resolve [{weak with noVersions := true},current] hidden = some 100 := by decide
example : resolve [weak] { hidden with defined := true } = some 100 := by decide
example : resolve [strong,{old with addr := 400}] ref = some 200 := by decide
example : resolve [{old with addr := 400},strong] ref = some 400 := by decide
example : resolve [current,current,weak] ref = some 100 := by decide
example : resolve [current,current,weak] target = some 300 := by decide
example : resolve [strong,strong,current] target = some 300 := by decide
example : resolve [strong,strong] target = none := by decide
example : resolve [{ strong with hiddenVersion := true }] target = none := by decide
example : resolve [{ strong with hiddenVersion := true }] ref = some 200 := by decide
example : resolve [{ strong with visibility := 2 },old,weak] ref = some 100 := by decide
example : resolve [old] {ref with versionName := some [0]} = some 200 := by decide
example : resolve [weak,{ weak with weak := false, addr := 600 }] ref = some 100 := by decide
example : resolveWith true [weak,{ weak with weak := false, addr := 600 }] ref =
    some 100 := by decide

end ResolveExamples

end Relr.Dynamic

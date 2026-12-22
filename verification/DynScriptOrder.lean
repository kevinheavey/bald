import IndexedList
import DynScriptEval
import DynScriptFiles
import DynMergeImage

namespace Relr.Dynamic.Script

inductive SortKey where
  | name
  | alignment
  | priority
  | reverse
  deriving Repr

structure Selector where
  patterns : List Pattern
  keys : List SortKey := []
  keep : Bool := false
  scope : Option Scope := none
  deriving Repr

def exactName (n : String) : Selector := {patterns := [.exact n]}

inductive Action where
  | assign (name : String) (tree : Tree)
  | bytes (count : Nat) (tree : Tree)
  | fill (pattern : Tree)
  | select (selector : Selector)
  | check (test : Tree)
  deriving Repr

structure Command where
  name : String
  address : Option Tree := none
  body : List Action := []
  assignment : Option Tree := none
  flags : Nat := 0
  nobits : Bool := false
  orphan : Bool := false
  bank : Option String := none
  load : Option Tree := none
  loadBank : Option String := none
  minimum : Option Tree := none
  subalign : Option Tree := none
  banks : List Region.Memory := []
  deriving Repr

def spelling (x : Merge.Input) := String.ofList (x.name.map Char.ofNat)

/-- COMMON and LARGE_COMMON are input selectors with BSS output names. -/
def defaultName (x : Merge.Input) :=
  if x.index == commonIndex then
    if x.flags &&& 0x10000000 != 0 then ".lbss" else ".bss"
  else spelling x

def acceptsName (name : String) : Action → Bool
  | .select sel => sel.patterns.any (Pattern.test name)
  | _ => false

def accepts (x : Merge.Input) : Action → Bool
  | .select s =>
    match s.scope with
    | none => acceptsName (spelling x) (.select s)
    | some (.files f ps) =>
      let file := if x.index == commonIndex then (f.owners.lookup x.file).getD ps.size else x.file
      f.test ps file (spelling x) s.patterns
    | some (.residual slots) =>
      slots.contains (x.file,x.index) && acceptsName (spelling x) (.select s)
  | _ => false

def qualified (cs : List Command) :=
  cs.any fun c => c.body.any fun
    | .select s => s.scope.isSome
    | _ => false

def attach (paths : Origins) (owners : List (Nat × Nat)) : Action → Action
  | .select s =>
    match s.scope with
    | some (.files f _) => .select {s with scope := some (.files {f with owners} paths)}
    | _ => .select s
  | a => a

def withOrigins (paths : Origins) (cs : List Command) (owners : List (Nat × Nat) := []) :=
  if paths.isEmpty then cs else cs.map fun c => {c with body := c.body.map (attach paths owners)}

/-- GNU SORT_BY_INIT_PRIORITY uses the last decimal component.
Legacy .ctors and .dtors lists count down from 65535. -/
def priority (x : Merge.Input) : Option Nat := do
  let digits := (x.name.reverse.takeWhile (· != 46)).reverse
  guard (digits.length < x.name.length && !digits.isEmpty && digits.all (fun c => 48 ≤ c && c ≤ 57))
  let n := digits.foldl (fun a c => min (2^31) (a * 10 + (c-48))) 0
  let stem := x.name.take (x.name.length - digits.length)
  if stem == ".ctors.".toList.map Char.toNat || stem == ".dtors.".toList.map Char.toNat then
    guard (n ≤ 65535)
    return 65535-n
  guard (n < 2^31)
  return n

def byPriority (x y : Merge.Input) :=
  match priority x, priority y with
  | some a, some b => if a == b then decide (spelling x ≤ spelling y) else decide (a < b)
  | _,_ => decide (spelling x < spelling y)

def earlier (x y : Merge.Input) : List SortKey → Bool
  | [] => true
  | .name::ks => if x.name == y.name then earlier x y ks else spelling x < spelling y
  | .priority::ks => if x.name == y.name then earlier x y ks else byPriority x y
  | .reverse::.priority::ks => if x.name == y.name then earlier x y ks else byPriority y x
  | .reverse::ks => if x.name == y.name then earlier x y ks else spelling y < spelling x
  | .alignment::ks => if x.align == y.align then earlier x y ks else y.align < x.align

def sortedInputs (a : Action) (xs : List Merge.Input) :=
  match a with
  | .select sel =>
    if sel.keys.isEmpty then xs else xs.mergeSort (fun x y => earlier x y sel.keys)
  | _ => xs

theorem sorted_perm (a : Action) (xs : List Merge.Input) : (sortedInputs a xs).Perm xs := by
  cases a <;> try exact List.Perm.refl _
  simp only [sortedInputs]
  split
  · exact List.Perm.refl _
  · exact List.mergeSort_perm _ _

def takeInputs (a : Action) (xs : List Merge.Input) := sortedInputs a (xs.filter (fun x => accepts x a))

def skipInputs (a : Action) (xs : List Merge.Input) := xs.filter (fun x => !accepts x a)

def selectors : List Command → List Action
  | [] => []
  | c::cs => match c.assignment with
    | some _ => selectors cs
    | none => c.body ++ selectors cs

/-- KEEP contributes additional roots to the ordinary input graph. -/
def kept (cs : List Command) (x : Merge.Input) :=
  (selectors cs).any fun a => match a with
    | .select sel => sel.keep && accepts x a
    | _ => false

def claims (cmd : Command) (x : Merge.Input) := cmd.body.any (accepts x)

def unclaimed (cmds : List Command) (xs : List Merge.Input) :=
  xs.filter fun x => !cmds.any (fun c => claims c x)

theorem omitted (cmds : List Command) (xs : List Merge.Input) (x : Merge.Input) :
    x ∈ unclaimed cmds xs ↔ x ∈ xs ∧ ∀ c ∈ cmds, ∀ a ∈ c.body, accepts x a = false := by
  simp [unclaimed,claims,← Bool.not_eq_true,List.any_eq_true]

def describe (xs : List Merge.Input) (c : Command) :=
  let members := xs.filter (claims c)
  {c with
    flags := members.foldl (fun (f : Nat) (x : Merge.Input) => f ||| x.flags) 0,
    nobits := c.nobits || (!members.isEmpty && members.all (·.kind == 8))}

/-- A file-qualified rule can claim only some occurrences of a name.
An earlier orphan of that name may consume only the unused slots. -/
def residual (cs : List Command) (xs : List Merge.Input) : Option Scope :=
  if qualified cs then some (.residual (xs.map fun x => (x.file,x.index))) else none

def fallback (scope : Option Scope) (x : Merge.Input) : Selector :=
  {exactName (spelling x) with scope}

def orphan (scope : Option Scope) (x : Merge.Input) : Command :=
  {name := defaultName x, body := [.select (fallback scope x)], flags := x.flags,
   nobits := x.kind == 8,orphan := true}

theorem orphan_slot {cs : List Command} (h : qualified cs) (xs : List Merge.Input)
    (x y : Merge.Input) (claimed : claims (orphan (residual cs xs) x) y) :
    ∃ z ∈ xs, z.file = y.file ∧ z.index = y.index := by
  simp [claims,orphan,residual,h,fallback,accepts] at claimed
  obtain ⟨z,m,a,b⟩ := claimed.1
  exact ⟨z,m,a,b⟩

def anchor (c : Command) :=
  if c.flags.testBit 10 then ".tdata"
  else if c.nobits then ".bss"
  else if c.flags.testBit 0 then ".data"
  else if c.flags.testBit 2 then ".text" else ".rodata"

def scored (c : Command) :=
  let w := c.flags.testBit 0
  let x := c.flags.testBit 2
  let large := c.flags.testBit 28
  let attrs := if !w && !x then (if large then 0 else 512)+2048
    else if x then
      if large then (if w then 65536 else 1024) else (if w then 8192 else 4096)
    else 16384 + (if c.flags.testBit 10 then 0 else 128)+256+(if large then 512 else 0)
  2^27 + attrs + if c.nobits then 64 else 0

def nextCmd : List Command → Nat
  | [] => 0
  | c::cs => if c.assignment.isSome && c.name != "." then 1+nextCmd cs else 0

def after (i : Nat) (cs : List Command) := i+1+nextCmd (cs.drop (i+1))

def gnuPos (cs : List Command) (c : Command) :=
  let candidates := cs.indexed
  let name := anchor c
  let prev := candidates.reverse.find? (fun x => x.2.orphan && anchor x.2 == name)
  let named := candidates.find? (fun x => x.2.name == name)
  let same := candidates.reverse.find? (fun x => x.2.flags == c.flags && x.2.nobits == c.nobits)
  match prev.orElse (fun _ => named.orElse (fun _ => same)) with
  | none => 0
  | some (i,_) => after i cs

def proximity (a b : Nat) := if a == b then 32 else 31 - (a ^^^ b).log2

def chooseBest (v : Nat) (prev : Option (Nat × Nat)) (x : Nat × Nat) :=
  match prev with
  | none => some x
  | some (_,r) =>
    let s := proximity v x.2
    let old := proximity v r
    if s > old || (s == old && x.2 ≤ v) then some x else prev

theorem closest (v : Nat) (xs : List (Nat × Nat)) (best : Nat × Nat)
    (h : xs.foldl (chooseBest v) none = some best) :
    best ∈ xs ∧ ∀ x ∈ xs, proximity v x.2 ≤ proximity v best.2 := by
  have go (ys : List (Nat × Nat)) (p : Option (Nat × Nat))
      (he : ys.foldl (chooseBest v) p = some best) :
      best ∈ p.toList ++ ys ∧ ∀ x ∈ p.toList ++ ys, proximity v x.2 ≤ proximity v best.2 := by
    induction ys generalizing p with
    | nil => simp at he; subst p; simp
    | cons x ys ih =>
      rw [List.foldl_cons] at he
      cases p with
      | none => exact ih (some x) he
      | some y =>
        have k := ih _ he
        simp only [chooseBest] at k
        split at k <;> rename_i t <;> simp at k t ⊢
        · have sub : proximity v y.2 ≤ proximity v x.2 := by omega
          exact ⟨.inr k.1,Nat.le_trans sub k.2.1,k.2⟩
        · have sub : proximity v x.2 ≤ proximity v y.2 := by omega
          exact ⟨k.1.imp_right Or.inr,k.2.1,Nat.le_trans sub k.2.1,k.2.2⟩
  exact go xs none h

def lldPos (cs : List Command) (c : Command) :=
  let ranked := cs.indexed.filterMap fun (i,x) =>
    if x.flags == 0 then none else some (i,scored x)
  let v := scored c
  match ranked.foldl (chooseBest v) none with
  | none => cs.length
  | some (i,r) =>
    if r ≤ v then after i cs else
    i - ((cs.take i).reverse.takeWhile fun (x : Command) => x.flags == 0).length

def insertAt (cs : List Command) (c : Command) (i : Nat) :=
  cs.take i ++ c::cs.drop i

def placeOrphan (lld : Bool) (cs : List Command) (c : Command) :=
  insertAt cs c (if lld then lldPos cs c else gnuPos cs c)

def sorted (lld : Bool) (os : List Command) :=
  if lld then os.mergeSort (fun a b => scored a ≤ scored b) else os

def order (lld : Bool) (cs os : List Command) :=
  (sorted lld os).foldl (placeOrphan lld) cs

theorem inserted (cs : List Command) (c : Command) (i : Nat) :
    cs.Sublist (insertAt cs c i) ∧ (insertAt cs c i).Perm (c::cs) := by
  have h := (List.Sublist.refl (cs.take i)).append (List.Sublist.cons c (List.Sublist.refl (cs.drop i)))
  rw [List.take_append_drop] at h
  refine ⟨h,?_⟩
  have p : (insertAt cs c i).Perm (c::(cs.take i ++ cs.drop i)) := List.perm_middle
  simpa using p

theorem inventory (lld : Bool) (cs os : List Command) :
    cs.Sublist (order lld cs os) ∧ (order lld cs os).Perm (os ++ cs) := by
  have aux (extras acc : List Command) :
      let r := extras.foldl (placeOrphan lld) acc
      acc.Sublist r ∧ r.Perm (extras ++ acc) := by
    induction extras generalizing acc with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨s,p⟩ := ih (placeOrphan lld acc x)
      have add := inserted acc x (if lld then lldPos acc x else gnuPos acc x)
      exact ⟨add.1.trans s,(p.trans (add.2.append_left xs)).trans List.perm_middle⟩
  have perm : (sorted lld os).Perm os := by
    unfold sorted
    split
    · exact List.mergeSort_perm _ _
    · exact .refl _
  obtain ⟨s,p⟩ := aux (sorted lld os) cs
  exact ⟨s,p.trans (perm.append_right _)⟩

def expand (lld : Bool) (cs : List Command) (xs : List Merge.Input) :=
  let extra := unclaimed cs xs
  order lld (cs.map (describe xs)) (extra.map (orphan (residual cs extra)))

end Relr.Dynamic.Script

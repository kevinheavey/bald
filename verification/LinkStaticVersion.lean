import LinkReferenceNames

/-! GNU .symver spellings in an ordinary symbol table. Version
definitions in shared objects use the separate dynamic linker. -/
namespace LinkReference.StaticVersion
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

abbrev Name := List Nat

structure Default where
  base : Name
  tag : Name
  deriving DecidableEq

def Default.full (v : Default) := v.base ++ [64,64] ++ v.tag
def Default.exact (v : Default) := v.base ++ [64] ++ v.tag

def parse (xs : Name) : Option Default := do
  let [base,[],tag] := xs.splitOn 64 | none
  guard (!base.isEmpty && !tag.isEmpty)
  return ⟨base,tag⟩

/-- Consult the other spellings for extraction. LLD does not search a
default definition under its explicit version. Do this only after
validating the archive index against its original declarations. -/
def aliases (flavor : Option Flavor) (d : Defn) : List Defn :=
  if external d.key then
    match parse (bytesOfKey d.key) with
    | none => [d]
    | some v => [d,{d with key := key v.base}] ++
        if flavor == some .lld then [] else [{d with key := key v.exact}]
  else [d]

def lookupView (flavor : Option Flavor) (o : Object) : Object :=
  {o with defs := o.defs.flatMap (aliases flavor)}

theorem view_slots (flavor : Option Flavor) (o : Object) : (lookupView flavor o).fileSlot = o.fileSlot := rfl

theorem alias_source {flavor : Option Flavor} {o : Object} {d : Defn} (h : d ∈ (lookupView flavor o).defs) :
    ∃ x ∈ o.defs, d = x ∨ ∃ v, external x.key ∧ parse (bytesOfKey x.key) = some v ∧
      (d = {x with key := key v.base} ∨ d = {x with key := key v.exact}) := by
  obtain ⟨x,m,mem⟩ := List.mem_flatMap.mp h
  refine ⟨x,m,?_⟩
  unfold aliases at mem
  split at mem
  · rename_i ext
    split at mem
    · exact .inl (List.mem_singleton.mp mem)
    · rename_i v ok
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .inl rfl
      refine .inr ⟨v,ext,ok,?_⟩
      split at rest
      · exact .inl (by simpa using rest)
      · simpa using rest
  · exact .inl (List.mem_singleton.mp mem)

def collect (f : FileInfo) :=
  f.symbols.toList.filterMap fun s =>
    if s.binding != 0 && s.sect != 0 && s.name.contains 64 then parse s.name else none

/-- The default definition retains its physical spelling. A redirected
name shares its bindings with that definition. -/
structure Alias where
  name : Name
  target : Default
  deriving DecidableEq

def canonical (as : List Alias) (n : Name) :=
  match as.find? (fun a => a.name == n) with
  | none => n
  | some a => a.target.full

theorem canonical_source {as n} (changed : canonical as n ≠ n) :
    ∃ a ∈ as, n = a.name ∧ canonical as n = a.target.full := by
  unfold canonical at *
  split
  · rename_i h
    rw [h] at changed
    exact False.elim (changed rfl)
  · rename_i a h
    have hit := List.find?_some h
    exact ⟨a,List.mem_of_find?_eq_some h,(by simpa using hit : a.name = n).symm,rfl⟩

/-- LLD may omit the version suffix of a statically bound symbol.
Keep literal at signs and incomplete names out of this alternative. -/
def bare (n : Name) : Option Name := do
  match n.splitOn 64 with
  | [base,tag] | [base,[],tag] => do
    guard (!base.isEmpty && !tag.isEmpty)
    return base
  | _ => none

end LinkReference.StaticVersion

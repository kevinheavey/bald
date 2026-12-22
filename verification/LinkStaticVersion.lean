import LinkReferenceNames

/-! GNU .symver spellings in an ordinary symbol table. Version
definitions in shared objects use the separate dynamic linker. -/
namespace LinkReference.StaticVersion
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

abbrev Name := List Nat

structure Default where
  base : Name
  tag : Name

def Default.full (v : Default) := v.base ++ [64,64] ++ v.tag
def Default.exact (v : Default) := v.base ++ [64] ++ v.tag

def parse (xs : Name) : Option Default := do
  let [base,[],tag] := xs.splitOn 64 | none
  guard (!base.isEmpty && !tag.isEmpty)
  return ⟨base,tag⟩

/-- Consult all three spellings for extraction. Do this only after
validating the archive index against its original declarations. -/
def aliases (d : Defn) : List Defn :=
  if external d.key then
    match parse (bytesOfKey d.key) with
    | none => [d]
    | some v => [d,{d with key := key v.base},{d with key := key v.exact}]
  else [d]

def lookupView (o : Object) : Object := {o with defs := o.defs.flatMap aliases}

theorem view_slots (o : Object) : (lookupView o).fileSlot = o.fileSlot := rfl

theorem alias_source {o : Object} {d : Defn} (h : d ∈ (lookupView o).defs) :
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
      exact .inr ⟨v,ext,ok,by simpa using rest⟩
  · exact .inl (List.mem_singleton.mp mem)

def collect (f : FileInfo) :=
  f.symbols.toList.filterMap fun s =>
    if s.binding != 0 && s.sect != 0 && s.name.contains 64 then parse s.name else none

/-- The default definition retains its physical spelling. Only a
matching version or unqualified name can be redirected to it. -/
def canonical (vs : List Default) (n : Name) :=
  match vs.find? (fun v => v.base == n || v.exact == n) with
  | none => n
  | some v => v.full

theorem canonical_source {vs n} (changed : canonical vs n ≠ n) :
    ∃ v ∈ vs, (n = v.base ∨ n = v.exact) ∧ canonical vs n = v.full := by
  unfold canonical at *
  split
  · rename_i h
    rw [h] at changed
    exact False.elim (changed rfl)
  · rename_i v h
    have hit := List.find?_some h
    simp only [Bool.or_eq_true,beq_iff_eq] at hit
    exact ⟨v,List.mem_of_find?_eq_some h,hit.imp Eq.symm Eq.symm,rfl⟩

/-- LLD may omit the version suffix of a statically bound symbol.
Keep literal at signs and incomplete names out of this alternative. -/
def bare (n : Name) : Option Name := do
  match n.splitOn 64 with
  | [base,tag] | [base,[],tag] => do
    guard (!base.isEmpty && !tag.isEmpty)
    return base
  | _ => none

end LinkReference.StaticVersion

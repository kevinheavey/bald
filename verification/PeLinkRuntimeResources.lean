import PeLinkRuntimeMemory
import PeLinkRuntimeSearch

/-! The resource directory: a tree of types, names and languages. -/
namespace PeLink
open CoreLink

/-- What names an entry: UTF-16 units or a number. -/
inductive ResourceId where
  | name (units : List Nat)
  | id (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Named entries come first. Windows searches one part or the other. -/
structure Level (α : Type) where
  named : Array (List Nat × α)
  numbered : Array (List Nat × α)
  deriving Repr, Inhabited

structure Resource where
  address : Nat
  size : Nat
  codePage : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Resources := Level (Level (Level Resource))

namespace Level

def entries (l : Level α) : List (ResourceId × α) :=
  l.named.toList.map (fun e => (.name e.1,e.2)) ++ l.numbered.toList.map (fun e => (.id e.1.head!,e.2))

private def side [Inhabited α] (xs : Array (List Nat × α)) (key : List Nat) (i : Nat) : Ordering :=
  if key = xs[i]!.1 then .eq else if key < xs[i]!.1 then .lt else .gt

private def pick [Inhabited α] (xs : Array (List Nat × α)) (key : List Nat) : Option α :=
  (search (side xs key) 0 xs.size).map fun i => xs[i]!.2

/-- Find an entry as Windows does. -/
def get? [Inhabited α] (l : Level α) : ResourceId → Option α
  | .name s => pick l.named s
  | .id n => pick l.numbered [n]

/-- Both parts are sorted, and no name repeats. -/
def sorted [Inhabited α] (l : Level α) : Bool :=
  adjacent (fun a b => a.1 < b.1) l.named && adjacent (fun a b => a.1 < b.1) l.numbered &&
    l.numbered.all fun e => e.1.length == 1

private theorem pick_exact [Inhabited α] {xs : Array (List Nat × α)}
    (h : adjacent (fun a b => decide (a.1 < b.1)) xs = true) {key : List Nat} {x : α} :
    pick xs key = some x ↔ (key,x) ∈ xs := by
  have order : Ordered (side xs key) xs.size := by
    intro i j lt hj
    have := adjacent_all (by simp only [decide_eq_true_eq]; exact fun _ _ _ => List.lt_trans) h i j lt hj
    simp only [decide_eq_true_eq] at this
    simp only [side]
    by_cases a : key < xs[j]!.1
    · refine .inr ?_
      rw [ite_eq_right (fun e => List.lt_irrefl _ (e ▸ a)),ite_eq_left a]
    · refine .inl ?_
      have after : xs[i]!.1 < key := by
        rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp a) with b | b
        · exact List.lt_trans this b
        · exact b ▸ this
      rw [ite_eq_right (fun e => List.lt_irrefl _ (e ▸ after)),ite_eq_right (fun b => List.lt_irrefl _ (List.lt_trans after b))]
  have hit (i : Nat) : side xs key i = .eq ↔ key = xs[i]!.1 := by
    simp only [side]
    split
    · simp [*]
    · split <;> simp [*]
  simp only [pick,Option.map_eq_some_iff,search_exact order,hit,Array.mem_iff_getElem]
  constructor
  · rintro ⟨i,⟨hi,rfl⟩,rfl⟩; exact ⟨i,hi,by simp [hi]⟩
  · rintro ⟨i,hi,e⟩; exact ⟨i,⟨hi,by simp [hi,e]⟩,by simp [hi,e]⟩

/-- The search finds exactly the entries of a sorted directory. -/
theorem get_exact [Inhabited α] {l : Level α} (h : l.sorted = true) {key : ResourceId} {x : α} :
    l.get? key = some x ↔ (key,x) ∈ l.entries := by
  simp only [sorted,Bool.and_eq_true] at h
  obtain ⟨⟨named,numbered⟩,one⟩ := h
  have one := Array.all_eq_true'.mp one
  cases key with
  | name s => simp [get?,entries,pick_exact named]
  | id n =>
    simp only [get?,entries,pick_exact numbered,List.mem_append,List.mem_map,Prod.mk.injEq,reduceCtorEq,false_and,
      and_false,exists_const,false_or,ResourceId.id.injEq,Array.mem_toList_iff]
    constructor
    · intro mem; exact ⟨_,mem,rfl,rfl⟩
    · rintro ⟨⟨k,y⟩,mem,rfl,rfl⟩
      have := one _ mem
      simp only [beq_iff_eq,List.length_eq_one_iff] at this
      obtain ⟨n,rfl⟩ := this
      exact mem

end Level

section
variable (m : Memory) (a size : Nat)

/-- A field inside the resource directory, at an offset. -/
private def inside (p n : Nat) : Result Nat := do
  require (p+n ≤ size) "resource directory entry points outside the directory"
  m.number (a+p) n

/-- A directory at an offset. Its entries must all be directories, or all
be resources. -/
private def level (p : Nat) (deeper : Bool) (child : Nat → Result α) : Result (Level α) := do
  let named ← inside m a size (p+12) 2
  let numbered ← inside m a size (p+14) 2
  let entry := fun i => do
    let key ← inside m a size (p+16+8*i) 4
    let data ← inside m a size (p+20+8*i) 4
    require (data.testBit 31 == deeper) "resource tree does not have three levels"
    let key ← if i < named then do
        require (key.testBit 31) "named resource entry without a name"
        let s := key%2^31
        (List.range (← inside m a size s 2)).mapM fun j => inside m a size (s+2+2*j) 2
      else do
        require (key < 65536) "invalid resource number"
        pure [key]
    return (key,← child (data%2^31))
  let all := (← (List.range (named+numbered)).mapM entry).toArray
  return ⟨all.extract 0 named,all.extract named all.size⟩

private def resource (p : Nat) : Result Resource := do
  require ((← inside m a size (p+12) 4) == 0) "invalid resource"
  return ⟨← inside m a size p 4,← inside m a size (p+4) 4,← inside m a size (p+8) 4⟩
end

/-- The resource directory of `size` bytes at `a`. -/
def Memory.resourcesAt (m : Memory) (a size : Nat) : Result Resources :=
  level m a size 0 true fun p => level m a size p true fun p => level m a size p false (resource m a size)

/-- What the resource directory means. -/
structure ResourceFacts (m : Memory) (a size : Nat) (t : Resources) : Prop where
  read : m.resourcesAt a size = .ok t
  types : t.sorted = true
  names : ∀ e ∈ t.entries, e.2.sorted = true
  languages : ∀ e ∈ t.entries, ∀ f ∈ e.2.entries, f.2.sorted = true
  data : ∀ e ∈ t.entries, ∀ f ∈ e.2.entries, ∀ g ∈ f.2.entries,
    g.2.size = 0 ∨ m.mapped g.2.address g.2.size = true

def Memory.checkResourcesAt (m : Memory) (a size : Nat) : Result Resources := do
  let t ← m.resourcesAt a size
  require (t.sorted && t.entries.all fun e => e.2.sorted && e.2.entries.all fun f => f.2.sorted)
    "unordered resource directory"
  require (t.entries.all fun e => e.2.entries.all fun f => f.2.entries.all fun g =>
    g.2.size == 0 || m.mapped g.2.address g.2.size) "unmapped resource"
  return t

theorem Memory.checkResourcesAt_sound {m : Memory} {a size : Nat} {t : Resources}
    (h : m.checkResourcesAt a size = .ok t) : ResourceFacts m a size t := by
  obtain ⟨_,read,h⟩ := bind_ok.mp h
  obtain ⟨_,sorted,h⟩ := bind_ok.mp h
  obtain ⟨_,data,h⟩ := bind_ok.mp h
  cases h
  simp only [require_ok,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq] at sorted data
  exact ⟨read,sorted.1,fun e he => (sorted.2 e he).1,fun e he => (sorted.2 e he).2,data⟩

def Memory.checkResources (m : Memory) : Result (Option Resources) :=
  match m.directory 2 with
  | none => .ok none
  | some (a,n) => return some (← m.checkResourcesAt a n)

/-- Find a resource by type, name and language. -/
def Level.find (t : Resources) (type name language : ResourceId) : Option Resource := do
  (← (← t.get? type).get? name).get? language

/-- The three searches find a resource exactly if the tree lists it there. -/
theorem ResourceFacts.find_exact {m : Memory} {a size : Nat} {t : Resources} (h : ResourceFacts m a size t)
    {type name language : ResourceId} {r : Resource} : t.find type name language = some r ↔
      ∃ names, (type,names) ∈ t.entries ∧ ∃ languages, (name,languages) ∈ names.entries ∧
        (language,r) ∈ languages.entries := by
  simp only [Level.find,Option.bind_eq_bind,Option.bind_eq_some_iff,Level.get_exact h.types]
  constructor
  · rintro ⟨names,ht,languages,hn,hl⟩
    have hn := (Level.get_exact (h.names _ ht)).mp hn
    exact ⟨names,ht,languages,hn,(Level.get_exact (h.languages _ ht _ hn)).mp hl⟩
  · rintro ⟨names,ht,languages,hn,hl⟩
    exact ⟨names,ht,languages,(Level.get_exact (h.names _ ht)).mpr hn,
      (Level.get_exact (h.languages _ ht _ hn)).mpr hl⟩

end PeLink

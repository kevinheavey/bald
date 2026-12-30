/-! The libraries of a Mach-O link as Bald lists them, and what each of its steps makes of that list. -/
namespace MachoLink.Libraries

/-- How a library is used. -/
structure Use where
  weak : Bool := false
  /-- Weak only because every use of it can do without. -/
  spared : Bool := false
  reexport : Bool := false
  upward : Bool := false
  needed : Bool := false
  /-- Nobody named it on the command line. -/
  implicit : Bool := false
  /-- The library that passes it on, by its place among the inputs. -/
  parent : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- A library in the list. -/
structure Row where
  name : String
  current : Nat
  compatibility : Nat
  /-- It can be left out if nothing uses it. -/
  strippable : Bool
  use : Use
  deriving DecidableEq, Repr, Inhabited

/-- An option on any request for a library applies to all of them. It stays implicit only if nobody named it. -/
def Use.join (a b : Use) : Use :=
  { a with weak := a.weak || b.weak, reexport := a.reexport || b.reexport, upward := a.upward || b.upward, needed := a.needed || b.needed,
           implicit := a.implicit && b.implicit }

/-- Add a library, or its options to the one with the same name. -/
def link (l : List Row) (x : Row) : List Row :=
  match l.findIdx? (·.name == x.name) with
  | none => l ++ [x]
  | some i => l.modify i fun y => { y with use := y.use.join x.use }

/-- One row for each name. -/
def joined (l : List Row) : List Row := l.foldl link []

/-- Whether a library goes that nothing uses. The system library never does. -/
def goes (all : Bool) (x : Row) : Bool :=
  x.name != "/usr/lib/libSystem.B.dylib" && (all || x.strippable || x.use.implicit) && !x.use.needed && !x.use.reexport

def names (l : List Row) : List String := l.map (·.name)

theorem findIdx_names (l : List Row) (n : String) : l.findIdx? (·.name == n) = (names l).findIdx? (· == n) := by
  unfold names; rw [List.findIdx?_map]; rfl

theorem names_link (l : List Row) (x : Row) : names (link l x) = if x.name ∈ names l then names l else names l ++ [x.name] := by
  unfold link
  rw [findIdx_names]
  cases h : (names l).findIdx? (· == x.name) with
  | none =>
    have : x.name ∉ names l := by
      intro m
      have := List.findIdx?_eq_none_iff.mp h _ m
      simp at this
    rw [ite_eq_right this]
    simp [names]
  | some i =>
    obtain ⟨inside,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have : x.name ∈ names l := by
      have : (names l)[i] = x.name := by simpa using is
      exact this ▸ List.getElem_mem inside
    rw [ite_eq_left this]
    apply List.ext_getElem?
    intro k
    simp only [names,List.getElem?_map,List.getElem?_modify]
    split <;> cases l[k]? <;> simp

theorem names_distinct {l : List Row} (h : (names l).Nodup) (x : Row) : (names (link l x)).Nodup := by
  rw [names_link]
  split
  · exact h
  · rename_i no
    rw [List.nodup_append]
    refine ⟨h,by simp,fun a ha b hb e => no ?_⟩
    rw [← List.mem_singleton.mp hb,← e]; exact ha

theorem foldl_distinct : ∀ (r l : List Row), (names l).Nodup → (names (r.foldl link l)).Nodup
  | [], _, h => h
  | x :: r, _, h => foldl_distinct r _ (names_distinct h x)

/-- No library is there twice. -/
theorem joined_distinct (l : List Row) : (names (joined l)).Nodup := foldl_distinct l [] (by simp [names])

/-- Places never change once a library has one. -/
theorem idx_link {l : List Row} {x : Row} {n : String} (h : n ∈ names l) : (names (link l x)).idxOf n = (names l).idxOf n := by
  rw [names_link]
  split
  · rfl
  · rw [List.idxOf_append,ite_eq_left h]

theorem mem_link {l : List Row} {x : Row} {n : String} (h : n ∈ names l) : n ∈ names (link l x) := by
  rw [names_link]; split; exact h; exact List.mem_append_left _ h

theorem own_link (l : List Row) (x : Row) : x.name ∈ names (link l x) := by
  rw [names_link]; split; assumption; simp

theorem mem_foldl : ∀ (r : List Row) {l : List Row} {n : String}, n ∈ names l → n ∈ names (r.foldl link l)
  | [], _, _, h => h
  | _ :: r, _, _, h => mem_foldl r (mem_link h)

theorem mem_joined {l : List Row} {x : Row} (h : x ∈ l) : x.name ∈ names (joined l) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  rw [joined,List.foldl_append,List.foldl_cons]
  exact mem_foldl b (own_link _ x)

end MachoLink.Libraries

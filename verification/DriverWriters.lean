import DriverWritersStores
import DriverWritersLayout

/-! The six concurrent writers of a fixed-address static ELF link. The driver
splits the file at symtab_off. Unloaded input (e.g. debug information) can
still lie between the last loaded byte and that split. -/
namespace DriverWriters
open LinkRoutes

def groups (one : Content) (two three four five : Stores) : Group → Stores
  | .inputs => one.inputs
  | .dynamic => two
  | .frames => three
  | .notes => one.notes
  | .tables => four
  | .headers => five

def order : List Group := [.inputs,.dynamic,.frames,.notes,.tables,.headers]

namespace Plan
variable (p : Plan)

def input (i : Nat) := p.Room .inputs i ∨ p.image.finish ≤ i ∧ i < p.base

/-- The region in HeaderStage.Left.same, including the unloaded tail. -/
def metadata (i : Nat) := i < p.front ∨ p.Room .notes i ∨ p.image.finish ≤ i

/-- Byte ranges of the individual buffers passed to the writers, and frame
conditions on their *results*. For a static link without a dynamic job the
second list is empty. The joint header condition covers three lists. -/
structure Facts (w : Group → Stores) : Prop where
  checked : p.Checked
  fits : ∀ g, ∀ x ∈ w g, x.1 < p.size
  contents : Preserves p.size (w .inputs) p.input
  dynamic : Preserves p.size (w .dynamic) (p.Room .dynamic)
  unwind : Preserves p.size (w .frames) (p.Room .frames)
  leaves : Preserves p.size (w .notes ++ w .tables ++ w .headers) p.metadata
  notes : ∀ x ∈ w .notes, p.front ≤ x.1 ∧ x.1 < p.image.finish
  symbols : ∀ x ∈ w .tables, p.base ≤ x.1
  elf : ∀ x ∈ w .headers, x.1 < p.front

def Owns (g : Group) (i : Nat) : Prop :=
  p.Room g i ∨ (g = .inputs ∧ p.image.finish ≤ i ∧ i < p.base) ∨
    (g = .tables ∧ p.base ≤ i) ∨ (g = .headers ∧ i < p.front)

variable {p} {w : Group → Stores}

theorem Facts.owns (h : p.Facts w) (g : Group) (x) (m : x ∈ w g) : p.Owns g x.1 := by
  have lt := h.fits g x m
  cases g with
  | inputs =>
    rcases h.contents.store m lt with room | tail
    · exact .inl room
    · exact .inr (.inl ⟨rfl,tail⟩)
  | dynamic => exact .inl (h.dynamic.store m lt)
  | frames => exact .inl (h.unwind.store m lt)
  | notes =>
    obtain ⟨lo,hi⟩ := h.notes x m
    rcases h.leaves.store (x := x) (by simp [m]) lt with front | note | tail
    · omega
    · exact .inl note
    · omega
  | tables => exact .inr (.inr (.inl ⟨rfl,h.symbols x m⟩))
  | headers => exact .inr (.inr (.inr ⟨rfl,h.elf x m⟩))

theorem owner (ok : p.Checked) {a b i} (x : p.Owns a i) (y : p.Owns b i) : a = b := by
  have sorted := ok.sorted
  rcases x with x | ⟨rfl,l,h⟩ | ⟨rfl,l⟩ | ⟨rfl,h⟩ <;>
    rcases y with y | ⟨rfl,l',h'⟩ | ⟨rfl,l'⟩ | ⟨rfl,h'⟩
  · exact unique ok x y
  all_goals first | rfl | (have := bounds ok x; omega) | (have := bounds ok y; omega) | omega

theorem Facts.apart (h : p.Facts w) : Apart (order.map w) := by
  have distinct : order.Pairwise (· ≠ ·) := by decide
  apply List.pairwise_map.mpr
  apply distinct.imp
  intro a b ne x mx y my eq
  apply ne
  exact owner h.checked (h.owns a x mx) (eq.symm ▸ h.owns b y my : p.Owns b x.1)

theorem Facts.mixed (h : p.Facts w) {all} (mix : Mixed (order.map w) all) (old : ByteArray) :
    (∀ x ∈ all, x.1 < p.size) ∧ write old all = (order.map w).foldl write old := by
  refine ⟨?_,threads mix h.apart old⟩
  intro x mem
  obtain ⟨ws,m,mx⟩ := mixed_mem mix x mem
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
  exact h.fits g x mx

end Plan

/-- Exactly LinkRoutes.Faithful.apart, on the final layout only. -/
theorem apart {T : Types} {c : Calls T} {files : T.Files} {args : T.Args}
    (writers : ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o →
      Stage.assign c p = some a → c.contents p.settings p.files p.binding o a = some one →
      c.dynamic p.settings p.files p.binding o a = some two → c.unwind p.settings p.files p.binding o a = some three →
      c.tables p.settings p.files p.binding o a = some four → c.headers p.settings p.files p.binding o a = some five →
      ∃ plan : Plan, plan.Facts (groups one two three four five)) :
    ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o →
      Stage.assign c p = some a → c.contents p.settings p.files p.binding o a = some one →
      c.dynamic p.settings p.files p.binding o a = some two → c.unwind p.settings p.files p.binding o a = some three →
      c.tables p.settings p.files p.binding o a = some four → c.headers p.settings p.files p.binding o a = some five →
      Apart [one.inputs,two,three,one.notes,four,five] := by
  intro p o a one two three four five hp ho ha h1 h2 h3 h4 h5
  obtain ⟨_,h⟩ := writers p o a one two three four five hp ho ha h1 h2 h3 h4 h5
  exact h.apart

#print axioms apart
#print axioms Plan.Facts.mixed
end DriverWriters

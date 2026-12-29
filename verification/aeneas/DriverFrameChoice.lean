import DriverFrameChoiceMir
import DriverFrameChoiceSources

/-! Frame choices for ordinary direct GNU inputs. The projection starts
from the selected section directory. A Rust reader still has to supply
these headers and names in order. The mutable sink, packed class storage
and later layout passes must preserve the projected tag and merge ID
when reborrowed as BaldStage.Sections. -/
namespace DriverFrameChoice
open SystemLink LinkReference.Equivalence DriverGnuDomain

/-- SectionClass::of excludes SHT_NULL from NAMED before either walk.
All other reasons to skip the name lookup are left to the caller. -/
def guards (s : SystemLink.Contribution) (g : Guards) : Guards :=
  { g with named := s.kind != 0 && g.named }

def choose (r : Resolved) (f : Nat) (g : Nat → Guards) (i : Nat) : Choice :=
  let s := Live.at' r f i
  classify (guards s (g i)) (CoreLink.letters s.name)

theorem ordinary {r f i} (src : Directory r) (place : Live.Place r f i)
    (g : Nat → Guards) : choose r f g i ≠ .unwind := by
  intro frameRow
  obtain ⟨named,_,_,_,_,_,hit⟩ := (unwind_iff _ _).mp frameRow
  rcases src f i place with null | permitted
  · simp [guards,null] at named
  have exclude : ∀ s ∈ DriverDomainNames.permitted,
      frame (CoreLink.letters s) = false := by decide +kernel
  cases (exclude _ permitted).symm.trans hit

/-- The extracted branch supplies the same decision at every index.
A classifier returning successfully anywhere in the directory cannot
deliver a frame, even with a debug name rewrite or an arbitrary mask. -/
theorem decisions {p text edges} (checked : Mir.caller p text = some edges)
    {r f i} (src : Directory r) (place : Live.Place r f i) (g : Nat → Guards) :
    let s := Live.at' r f i
    Mir.classifyAt p edges (guards s (g i)) (CoreLink.letters s.name) = some (choose r f g i) ∧
    choose r f g i ≠ .unwind := by
  rw [Mir.accepted checked]
  exact ⟨Mir.lowered _ _ _, ordinary src place g⟩

theorem rows {r f i} (src : Directory r) (place : Live.Place r f i)
    (g : Nat → Guards) (a : Nat → Allocation) (order : List Nat) :
    ∃ row, (loop r.files[f]!.sections.size (choose r f g) a order)[i]? = some row ∧
      Decodes row ∧ row.target ≠ 1 := by
  refine ⟨_,slot _ _ _ order i place.2,?_⟩
  have dec : Decodes (if i ∈ order then write (a i) (choose r f g i) else dropped) := by
    split
    · exact (encoded _ _).mpr (ordinary src place g)
    · exact .inl rfl
  refine ⟨dec,?_⟩
  rcases dec with h | ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> omega

/-- In particular, the three non-frame cases needed by Route are
independent of the order of deliveries. This also covers the initial
zeroed slots omitted from the compact prepass. -/
theorem direct {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)
    {p text edges} (checked : Mir.caller p text = some edges)
    {f i} (atIndex : Live.Place selection.link.source f i)
    (g : Nat → Guards) (a : Nat → Allocation) (order : List Nat) :
    let r := selection.link.source
    let s := Live.at' r f i
    Mir.classifyAt p edges (guards s (g i)) (CoreLink.letters s.name) = some (choose r f g i) ∧
    choose r f g i ≠ .unwind ∧
    ∃ row, (loop r.files[f]!.sections.size (choose r f g) a order)[i]? = some row ∧
      Decodes row ∧ row.target ≠ 1 := by
  have src := directory ask files
  obtain ⟨step,noFrame⟩ := decisions checked src atIndex g
  exact ⟨step,noFrame,rows src atIndex g a order⟩

/-- Recover the coordinate bound from the returned slice. A reborrow
can change any non-merge offset without affecting route decoding. -/
theorem returned {r : Resolved} (src : Directory r) {f i : Nat} (file : f < r.files.size)
    {g : Nat → Guards} {a : Nat → Allocation} {order : List Nat} {row seen : Row}
    (slotAt : (loop r.files[f]!.sections.size (choose r f g) a order)[i]? = some row)
    (target : seen.target = row.target)
    (offset : seen.target = 2 → seen.offset = row.offset) :
    Decodes seen ∧ seen.target ≠ 1 := by
  have lt := (List.getElem?_eq_some_iff.mp slotAt).choose
  rw [size] at lt
  obtain ⟨_,atRow,dec,noFrame⟩ := rows src (f := f) (i := i) ⟨file,lt⟩ g a order
  cases Option.some.inj (slotAt.symm.trans atRow)
  refine ⟨?_,target ▸ noFrame⟩
  rcases dec with zero | ⟨two,small⟩ | ⟨id,bound,gt,sum⟩
  · exact .inl (target.trans zero)
  · have eq := target.trans two
    exact .inr (.inl ⟨eq,by rw [offset eq]; exact small⟩)
  · exact .inr (.inr ⟨id,bound,by omega,by omega⟩)

#print axioms returned
#print axioms ordinary
#print axioms decisions
#print axioms rows
#print axioms direct
end DriverFrameChoice

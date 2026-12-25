import LayoutKinds
import LayoutPlaces
import RoomNames
/-! The sections of the binners as rooms of an image. Stream 83 proves what GNU mode puts into each section (`Laid`), and `LayoutPlaces.rooms` are the rooms of the
sections that later steps get. If those steps only add to a section, the rooms hold the inputs as the claim about the layout asks (`LayoutContents`). -/
open Aeneas Aeneas.Std Result
namespace BinRooms
open LayoutContents
open RoomNames (filled)
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open OutputLookup StoreInput StoreLink StoreGnu BinRows
open LinkObjects (Part)
open LayoutPlaces (Use room rooms)
open SystemLink.Stages (Piece)
abbrev Out := bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- What the steps after the binners leave of a section. -/
structure Later (s : OutputSection) (o : Out) : Prop where
  size : s.size.val ≤ o.size.val
  align : s.align.val ∣ o.align.val ∧ o.align.val ≠ 0
  flags : ∀ i ∈ [0,1,2,10], o.flags.val.testBit i = s.flags.val.testBit i
  type_ : o.sh_type.val = s.sh_type.val

/-- The program has all of these sections in memory. -/
theorem loaded {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, Means m.1 (meant m)) {k : Nat} {s : OutputSection}
    (at_ : last.secs.val[k]? = some s) : s.flags.val.testBit 1 = true := by
  obtain ⟨m,mm,e⟩ := filled L at_
  refine (asks L (fun m mm _ => means m mm) at_ (by decide)).mpr ⟨m,mm,e,?_⟩
  have two := (means m mm).plain.1
  have := congrArg (·.testBit 1) two
  rw [Nat.testBit_and,show Nat.testBit 2 1 = true from rfl,Bool.and_true] at this
  exact this

theorem rooms_at {uses : Nat → Use} {before : List Out} {k : Nat} {o : Out} (f : before[k]? = some o) : (rooms uses before)[k]? = some (room (uses k) o) := by
  unfold rooms; simp [List.getElem?_mapIdx,f]

/-- **The inputs lie in the rooms one after the other.** `mine` has the inputs of each section in their final order: that of the link, or for constructors the one that a
later step chose. -/
theorem finished {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, Means m.1 (meant m)) {uses : Nat → Use} {before : List Out}
    (later : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ o, before[k]? = some o ∧ Later s o) {mine : Nat → List Place} (sorted : ∀ k, (all.filter (·.2.1 == k)).Perm (mine k))
    (packed : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ stop ≤ s.size.val, ((mine k).map (·.2.2),stop) = RunPacking.pack 0 ((mine k).map (·.1.item))) :
    Finished id (rooms uses before) last all mine where
  sorted := sorted
  packed k s f := by
    obtain ⟨o,g,h⟩ := later k s f
    obtain ⟨stop,le,run⟩ := packed k s f
    have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means f)
    refine ⟨_,rooms_at g,stop,?_,run⟩
    unfold room
    rw [ite_eq_left live]
    exact Nat.le_trans le h.size
  align k s r f is := by
    obtain ⟨o,g,h⟩ := later k s f
    obtain rfl := Option.some.inj ((rooms_at g).symm.trans is)
    have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means f)
    unfold room
    rw [ite_eq_left live]
    show s.align.val ∣ max 1 o.align.val
    rw [Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr h.align.2)]
    exact h.align.1
  one j k _ _ e := e

/-- The order of the link is one of these orders. -/
theorem linked {last : OutSecs} {all : List Place} (L : Laid gnu last all) (k : Nat) (s : OutputSection) (at_ : last.secs.val[k]? = some s) :
    ∃ stop ≤ s.size.val, ((all.filter (·.2.1 == k)).map (·.2.2),stop) = RunPacking.pack 0 ((all.filter (·.2.1 == k)).map (·.1.item)) :=
  ⟨_,Nat.le_refl _,(L.holds k s at_).packed⟩

/-- **Each room has the kind of its section**, if `uses` says of it when its inputs can change. -/
theorem styled {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, Means m.1 (meant m)) {uses : Nat → Use} {before : List Out}
    (later : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ o, before[k]? = some o ∧ Later s o) {piece : Place → Piece}
    (used : ∀ (k : Nat) s, last.secs.val[k]? = some s → (uses k).head = 0 ∧ ∀ p ∈ (all.filter (·.2.1 == k)).map piece,
      (uses k).change = if s.flags.val.testBit 0 then SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} else .never)
    (k : Nat) (s : OutputSection) (at_ : last.secs.val[k]? = some s) :
    ∃ r, (rooms uses before)[id k]? = some r ∧ Styled r s ((all.filter (·.2.1 == k)).map piece) := by
  obtain ⟨o,g,h⟩ := later k s at_
  have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means at_)
  refine ⟨_,rooms_at g,?_⟩
  unfold room
  rw [ite_eq_left live]
  exact ⟨fun c => (h.flags 2 (by simp)).trans c,fun z => h.type_.symm.trans (by simpa using z),h.flags 10 (by simp),fun n => by simpa using h.type_.trans n,(used k s at_).1,(used k s at_).2⟩

#print axioms finished
#print axioms linked
#print axioms styled
end BinRooms

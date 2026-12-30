import LayoutKinds
import LayoutPlaces
import RoomNames
import SectionCourse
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

/-- What the steps after the binners leave of a section. They can put bytes of their own in front, such as the copies of a library's variables in `.bss`, and more behind.
`stop` is where the inputs end if the section starts with them. A step that sorts them can change it. -/
structure Later (s : OutputSection) (o : Out) (front stop : Nat) : Prop where
  size : front + stop ≤ o.size.val
  start : s.align.val ∣ front
  align : s.align.val ∣ o.align.val ∧ o.align.val ≠ 0
  flags : ∀ i ∈ [0,1,2,10], o.flags.val.testBit i = s.flags.val.testBit i
  /-- A step can store the zeros of a section, for example of `.data.rel.ro` before a GOT. -/
  zero : o.sh_type.val = 8 → s.sh_type.val = 8
  note : s.sh_type.val = 7 → o.sh_type.val = 7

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

/-- **The inputs lie in the rooms one after the other.** `mine` has the inputs of each section in their final order: that of the link (`unsorted`), or the one that a
later step chose, such as for constructors (`LaidRows`). -/
theorem finished {last : OutSecs} {all : List Row} (L : Laid gnu last (all.map (·.1))) {meant : Place → Part} (means : ∀ m ∈ all.map (·.1), Means m.1 (meant m)) {uses : Nat → Use} {before : List Out}
    {front stop : Nat → Nat} (later : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ o, before[k]? = some o ∧ Later s o (front k) (stop k)) {mine : Nat → List Row}
    (sorted : ∀ k, (all.filter (·.1.2.1 == k)).Perm (mine k)) (packed : ∀ (k : Nat) s, last.secs.val[k]? = some s → Stands (front k) (stop k) (mine k)) :
    Finished id (rooms uses before) last all mine front where
  sorted := sorted
  packed k s f := by
    obtain ⟨o,g,h⟩ := later k s f
    have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means f)
    refine ⟨_,rooms_at g,stop k,?_,packed k s f⟩
    unfold room
    rw [ite_eq_left live]
    exact h.size
  align k s r f is := by
    obtain ⟨o,g,h⟩ := later k s f
    obtain rfl := Option.some.inj ((rooms_at g).symm.trans is)
    have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means f)
    unfold room
    rw [ite_eq_left live]
    show s.align.val ∣ max 1 o.align.val
    rw [Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr h.align.2)]
    exact h.align.1
  start k s f := by
    obtain ⟨o,-,h⟩ := later k s f
    exact h.start
  one j k _ _ e := e

/-- The order of the link is one of these orders. -/
theorem linked {last : OutSecs} {all : List Place} (L : Laid gnu last all) (k : Nat) (s : OutputSection) (at_ : last.secs.val[k]? = some s) :
    ((all.filter (·.2.1 == k)).map (·.2.2),s.size.val) = RunPacking.pack 0 ((all.filter (·.2.1 == k)).map (·.1.item)) :=
  (L.holds k s at_).packed

/-- So a section that no step sorts keeps its inputs where the binners stored them, behind what the linker puts first. -/
theorem unsorted {last : OutSecs} {all : List Row} (L : Laid gnu last (all.map (·.1))) {k d : Nat} {s : OutputSection} (at_ : last.secs.val[k]? = some s)
    (still : ∀ m ∈ all, m.1.2.1 = k → m.2.offset = d + m.1.2.2) : Stands d s.size.val (all.filter (·.1.2.1 == k)) := by
  have h := linked L k s at_
  rw [List.filter_map,List.map_map,List.map_map] at h
  refine ⟨_,h,?_⟩
  rw [List.map_map]
  refine List.map_congr_left fun m mm => ?_
  obtain ⟨mm,e⟩ := List.mem_filter.mp mm
  exact still m mm (by simpa using e)

/-- **Each room has the kind of its section**, if `uses` says of it when its inputs can change. -/
theorem styled {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, Means m.1 (meant m)) {uses : Nat → Use} {before : List Out} {front stop : Nat → Nat}
    (later : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ o, before[k]? = some o ∧ Later s o (front k) (stop k)) {mine : Nat → List Piece}
    (used : ∀ (k : Nat) s, last.secs.val[k]? = some s → (uses k).head = 0 ∧ ∀ p ∈ mine k,
      (uses k).change = if s.flags.val.testBit 0 then SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} else .never)
    (k : Nat) (s : OutputSection) (at_ : last.secs.val[k]? = some s) :
    ∃ r, (rooms uses before)[id k]? = some r ∧ Styled r s (mine k) := by
  obtain ⟨o,g,h⟩ := later k s at_
  have live : o.flags.val.testBit 1 = true := (h.flags 1 (by simp)).trans (loaded L means at_)
  refine ⟨_,rooms_at g,?_⟩
  unfold room
  rw [ite_eq_left live]
  exact ⟨fun c => (h.flags 2 (by simp)).trans c,fun z => h.zero (by simpa using z),h.flags 10 (by simp),fun n => by simpa using h.note n,(used k s at_).1,(used k s at_).2⟩

/-- The plain view of a section, with `stop` for the end of its inputs. -/
def sec (s : OutputSection) (stop : Nat) : SectionCourse.Sec := ⟨bytes s.name,stop,s.align.val,s.flags.val,s.sh_type.val⟩
def out (o : Out) : SectionCourse.Sec := ⟨o.name.val.map (·.val),o.size.val,o.align.val,o.flags.val,o.sh_type.val⟩
def secs (last : OutSecs) (stop : Nat → Nat) : List SectionCourse.Sec := last.secs.val.mapIdx fun k s => sec s (stop k)

/-- **What the steps after the binners leave**, from what `SectionCourse` says of them. Steps follow each other there (`Step.trans`), whichever functions take them. -/
theorem later {last : OutSecs} {all : List Place} (L : Laid gnu last all) {before : List Out} {front stop : Nat → Nat} {new : List (List Nat)}
    (step : SectionCourse.Step (secs last stop) (before.map out) front new) (k : Nat) (s : OutputSection) (at_ : last.secs.val[k]? = some s) :
    ∃ o, before[k]? = some o ∧ Later s o (front k) (stop k) := by
  obtain ⟨t,there,g⟩ := step.kept k (sec s (stop k)) (by simp [secs,at_])
  obtain ⟨o,is,rfl⟩ := Option.map_eq_some_iff.mp (show (before[k]?).map out = some t by simpa using there)
  have grows : ∀ (xs : List Nat) n, n ≤ xs.foldl max n := by
    intro xs
    induction xs with
    | nil => exact fun _ => Nat.le_refl _
    | cons x xs ih => exact fun n => Nat.le_trans (Nat.le_max_left ..) (ih _)
  have pos : s.align.val ≠ 0 := by rw [(L.holds k s at_).align]; exact Nat.ne_of_gt (grows _ 1)
  exact ⟨o,is,g.size,g.shift,⟨g.align.1,g.align.2 pos⟩,g.flags,g.zero,g.note⟩

/-- The inputs lie in the rooms one after the other, behind what the linker puts first, whichever steps followed the binners. -/
theorem stepped {last : OutSecs} {all : List Row} (L : Laid gnu last (all.map (·.1))) {meant : Place → Part} (means : ∀ m ∈ all.map (·.1), Means m.1 (meant m)) {uses : Nat → Use} {before : List Out}
    {front stop : Nat → Nat} {new : List (List Nat)} (step : SectionCourse.Step (secs last stop) (before.map out) front new) {mine : Nat → List Row}
    (sorted : ∀ k, (all.filter (·.1.2.1 == k)).Perm (mine k)) (packed : ∀ (k : Nat) s, last.secs.val[k]? = some s → Stands (front k) (stop k) (mine k)) :
    Finished id (rooms uses before) last all mine front :=
  finished L means (later L step) sorted packed

/-- **The names of Bald's own tables stay free** until Bald makes them, if no input has them and no step makes such a section. -/
theorem free {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, BinDelivers.Loaded m → Means m.1 (meant m)) {t : String}
    (mt : t ∈ RoomNames.own) (none_ : ∀ m ∈ all, BinDelivers.Loaded m → (meant m).name ≠ LinkReserved.ascii t) (other : ∀ m ∈ all, ¬BinDelivers.Loaded m → bytes m.1.called ≠ LinkReserved.ascii t)
    {after : List SectionCourse.Sec} {front stop : Nat → Nat} {new : List (List Nat)} (step : SectionCourse.Step (secs last stop) after front new) (add : LinkReserved.ascii t ∉ new) :
    ∀ s ∈ after, s.name ≠ LinkReserved.ascii t :=
  step.fresh (fun s m => by
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨x,is,rfl⟩ := Option.map_eq_some_iff.mp (show (last.secs.val[k]?).map (fun x => sec x (stop k)) = some s by simpa [secs] using at_)
    exact RoomNames.unclaimed L means mt none_ other is) add

#print axioms finished
#print axioms later
#print axioms stepped
#print axioms free
#print axioms linked
#print axioms unsorted
#print axioms styled
end BinRooms

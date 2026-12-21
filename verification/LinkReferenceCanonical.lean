import LinkReferenceInput
import RelrParsedDual

/-! Exactly which bytes can a checked file change? The sparse writes
account for directory cells, input literals and relocation fields.
Only the constructor promises to zero the space between them. -/
namespace LinkReference.Canonical
open LinkPlan LinkObjects LinkLayout Relr Relr.Elf Relr.Store

def fields (j : Job) := plan j.source (layout j) (oracle j.source.input)

def claimed (j : Job) (p : Nat) : Prop :=
  (∃ c ∈ (directory j).cells, c.pos ≤ p ∧ p < c.stop) ∨
  (∃ f ∈ fields j, f.file ≤ p ∧ p < f.file + f.width)

def agrees (j : Job) (b c : ByteArray) : Prop :=
  b.size = c.size ∧ ∀ p, claimed j p → bytes b p = bytes c p

def zeroGaps (j : Job) (b : ByteArray) : Prop :=
  ∀ p, p < b.size → ¬ claimed j p → bytes b p = 0

variable {j : Job} {b c : ByteArray} {p a n : Nat}

private theorem inside (same : read (bytes b) a n = read (bytes c) a n)
    (lo : a ≤ p) (hi : p < a+n) : bytes b p = bytes c p := by
  have fit : p-a < (read (bytes b) a n).length := by rw [read_length];omega
  have fit' : p-a < (read (bytes c) a n).length := by rw [read_length];omega
  have eq : (read (bytes b) a n)[p-a] = (read (bytes c) a n)[p-a] :=
    List.getElem_of_eq same fit
  rwa [read_at,read_at,Nat.add_sub_of_le lo] at eq

private theorem window (same : ∀ p, a ≤ p → p < a+n → bytes b p = bytes c p) :
    read (bytes b) a n = read (bytes c) a n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [read_at,read_at]
  rw [read_length] at hi
  exact same _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)

theorem agreement (left : Executable j b) (right : Executable j c) : agrees j b c := by
  refine ⟨left.1.1.trans right.1.1.symm,?_⟩
  rintro p (⟨cell,mem,lo,hi⟩ | ⟨f,mem,lo,hi⟩)
  · have same := (left.1.2 cell mem).trans (right.1.2 cell mem).symm
    apply inside (a := cell.pos) (n := cell.width) _ lo hi
    rw [← (Metadata.number_octets ..).2,← (Metadata.number_octets ..).2,same]
  · exact inside ((left.2.valid.2 f mem).trans (right.2.valid.2 f mem).symm) lo hi

theorem preserves (ok : Executable j b) (same : agrees j b c) : Executable j c := by
  refine ⟨⟨same.1.symm.trans ok.1.1,?_⟩,ok.2.resolved,ok.2.placed,⟨?_,?_⟩,rfl⟩
  · intro cell mem
    have readEq : read (bytes b) cell.pos cell.width = read (bytes c) cell.pos cell.width :=
      window fun p lo hi => same.2 p (.inl ⟨cell,mem,lo,hi⟩)
    rw [number,← readEq]
    exact ok.1.2 cell mem
  · change Allowed c.size (fields j)
    rw [← same.1]
    exact ok.2.valid.1
  · intro f mem
    have readEq : read (bytes b) f.file f.width = read (bytes c) f.file f.width :=
      window fun p lo hi => same.2 p (.inr ⟨f,mem,lo,hi⟩)
    change read (bytes c) f.file f.width = _
    rw [← readEq]
    exact ok.2.valid.2 f mem

theorem pack_gap {size : Nat} {cs : List Cell} (ok : Cell.pack size cs = some b)
    (gap : ∀ x ∈ cs, x.stop ≤ p ∨ p+1 ≤ x.pos) : bytes b p = 0 := by
  have h := (Cell.pack_iff ..).mp ⟨b,ok⟩
  simp [Cell.pack,guard,(Cell.ready_iff ..).mpr h] at ok
  obtain ⟨_,eq⟩ := ByteStore.batchExact _ _ _ ok
  rw [eq]
  have frame := read_frame (bytes (Cell.zero size)) (cs.map Cell.write) p 1 (by
    intro w mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    rw [Cell.length]
    exact gap x m)
  have one (f : File) : read f p 1 = [f p] := by simp [Store.read]
  rw [one,one] at frame
  rw [List.cons.inj frame |>.1]
  unfold bytes
  split
  · simp [Cell.zero, ByteArray.get]
  rfl

theorem padding (ok : build j = some b) : zeroGaps j b := by
  obtain ⟨_,base,packed,wrote⟩ := phases.mp ok
  intro p _ gap
  have clear := frame wrote p 1 (by
    intro f mem
    apply Classical.byContradiction
    intro h
    exact gap (.inr ⟨f,mem,by omega,by omega⟩))
  have one (f : File) : read f p 1 = [f p] := by simp [Store.read]
  rw [one,one] at clear
  rw [List.cons.inj clear |>.1]
  exact pack_gap packed fun x mem => by
    apply Classical.byContradiction
    intro h
    exact gap (.inl ⟨x,mem,by omega,by omega⟩)

private theorem extensional (same : agrees j b c) (x : zeroGaps j b) (y : zeroGaps j c) :
    b = c := by
  have eq : ∀ i, i < b.size → bytes b i = bytes c i := by
    intro i h
    by_cases hit : claimed j i
    · exact same.2 i hit
    rw [x i h hit,y i (by rw [← same.1];exact h) hit]
  cases b with | mk b =>
  cases c with | mk c =>
  congr 1
  apply Array.ext same.1
  intro i hi hj
  have hi' : i < (ByteArray.mk b).size := hi
  have hj' : i < (ByteArray.mk c).size := hj
  have atByte := eq i hi
  rw [bytes,dite_eq_left hi',bytes,dite_eq_left hj'] at atByte
  exact UInt8.toNat_inj.mp atByte

/-- The independent checker sees every byte claimed by construction.
On a buildable input it accepts exactly the files that agree there. -/
theorem checked (built : build j = some b) :
    validate j c = true ↔ agrees j b c := by
  rw [validate_iff]
  exact ⟨agreement (build_correct built),preserves (build_correct built)⟩

theorem checked_file {r : Request} (prepared : prepare r = .ok j)
    (linked : link r = .ok b) : check r c = true ↔ agrees j b c := by
  obtain ⟨_,ok,built⟩ := (link_iff ..).mp linked
  rw [prepared] at ok
  cases ok
  simpa [check,prepared] using (checked (c := c) built)

/-- Positions alone. This condition involves no data read from the
candidate and no fit or resolution tests. -/
def Separated (j : Job) :=
  let d := directory j
  d.Protected (fields j) ∧ (∀ x ∈ d.cells, x.stop ≤ d.size) ∧ d.cells.Pairwise Cell.follows

theorem separated (ok : build j = some b) : Separated j := by
  obtain ⟨pr,base,packed,_⟩ := phases.mp ok
  have fits := (Cell.pack_iff ..).mp ⟨base,packed⟩
  exact ⟨pr,fun x m => (fits.2.1 x m).2.2,fits.2.2⟩

/-- A checked file witnesses that each directory value fits its
actual encoding. The live-field checks supply all remaining bounds. -/
theorem feasible (ok : Executable j b) (shape : Separated j) : Buildable j := by
  refine ⟨shape.1,⟨Nat.zero_le _,?_,shape.2.2⟩,ok.2.resolved,ok.2.placed,?_⟩
  · intro x m
    refine ⟨Nat.zero_le _,?_,shape.2.1 x m⟩
    rw [Cell.fits,← ok.1.2 _ m]
    exact (Metadata.number_octets ..).1
  rw [← ok.1.1]
  exact ok.2.valid.1

theorem canonical : build j = some b ↔
    Separated j ∧ validate j b = true ∧ zeroGaps j b := by
  constructor
  · exact fun ok => ⟨separated ok,roundTrip ok,padding ok⟩
  · rintro ⟨shape,validated,gaps⟩
    obtain ⟨file,built⟩ := (build_iff j).mpr (feasible ((validate_iff ..).mp validated) shape)
    rw [extensional ((checked built).mp validated) (padding built) gaps] at built
    exact built

theorem exact_file {r : Request} :
    link r = .ok b ↔ check r b = true ∧
      ∃ job, prepare r = .ok job ∧ Separated job ∧ zeroGaps job b := by
  rw [link_iff]
  cases prepared : prepare r with
  | error => simp
  | ok job => simp [check,prepared,canonical,and_left_comm]

end LinkReference.Canonical

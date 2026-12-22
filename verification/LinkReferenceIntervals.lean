import LinkReferenceCanonical
import LinkReferenceDirectory
import LinkReferenceStartupProofs

/-! The directory consists of ordered disjoint writes. The gaps between
its tables are alignment padding. No field of file-backed data shares
a byte with a directory write. -/
namespace LinkReference.Canonical
open LinkObjects LinkPlan LinkLayout
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def Interval (lo hi : Nat) (cs : List Cell) :=
  lo ≤ hi ∧ (∀ c ∈ cs, lo ≤ c.pos ∧ c.stop ≤ hi) ∧ cs.Pairwise Cell.follows

private theorem Interval.append {lo mid other hi : Nat} {xs ys : List Cell}
    (x : Interval lo mid xs) (y : Interval other hi ys) (le : mid ≤ other) :
    Interval lo hi (xs ++ ys) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  refine ⟨by omega,?_,List.pairwise_append.mpr ⟨c,f,?_⟩⟩
  · intro k m
    rcases List.mem_append.mp m with h | h
    · obtain ⟨l,r⟩ := b k h
      exact ⟨l,by omega⟩
    · obtain ⟨l,r⟩ := e k h
      exact ⟨by omega,r⟩
  exact fun p mp q mq => Nat.le_trans (b p mp).2 (Nat.le_trans le (e q mq).1)

private theorem table {α : Type} (emit : Nat → α → List Cell) (w : Nat)
    (piece : ∀ p x, Interval p (p+w) (emit p x)) (xs : List α) (base : Nat) :
    Interval base (base+xs.length*w)
      (xs.indexed.flatMap fun (i,x) => emit (base+i*w) x) := by
  suffices ∀ n, Interval (base+n*w) (base+(n+xs.length)*w)
      ((xs.indexedFrom n).flatMap fun (i,x) => emit (base+i*w) x) by
    simpa [List.indexed] using this 0
  induction xs with
  | nil => simp [List.indexedFrom,Interval]
  | cons x xs ih =>
    intro n
    have index : (x::xs).indexedFrom n = (n,x)::xs.indexedFrom (n+1) := by
      simp [List.indexedFrom]
    rw [index,List.flatMap_cons,List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega]
    exact (piece (base+n*w) x).append (ih (n+1)) (by simp [Nat.add_mul,Nat.add_assoc])

private theorem literals (p : Nat) (xs : List Nat) :
    Interval p (p+xs.length) (literalCells p xs) := by
  have row (k x : Nat) : Interval k (k+1) [⟨k,1,x⟩] := by
    simp [Interval,Cell.stop]
  have ok := table (fun k x => [⟨k,1,x⟩]) 1 row xs p
  simpa [literalCells,List.map_eq_flatMap] using ok

private theorem programsAt (j : Job) :
    Interval 0 (headerEnd j) (directory j).head := by
  have header (abi a b c d) : Interval 0 64 (elfHeader abi a b c d) := by
    simp [Interval,elfHeader,Cell.follows,Cell.stop]
  have ph (p d) : Interval p (p+56) (programCells p d) := by
    simp [Interval,programCells,Cell.follows,Cell.stop, List.pairwise_cons]
  have rows := table programCells 56 ph (programs j) 64
  rw [program_count,Nat.mul_comm (phCount j)] at rows
  exact ((header _ _ _ _ _).append rows (by decide)).append
    (literals (noteStart j) j.propertyBytes) (Nat.le_refl _)

private theorem indexWords (t : OutputTables) :
    Interval t.indexStart t.shoff t.indexCells := by
  have word (p : Nat) (s : Symbol) :
      Interval p (p+4) [⟨p,4,sectionWord s.shndx⟩] := by simp [Interval,Cell.stop]
  unfold OutputTables.indexCells OutputTables.shoff
  split
  · have cells := table (fun p s => [⟨p,4,sectionWord s.shndx⟩]) 4 word t.symbols t.indexStart
    have pad : Interval (t.indexStart+t.symbols.length*4)
        (t.indexStart+(t.symbols.length*4+7)/8*8) [] := by
      simp [Interval]
      omega
    simpa only [List.append_nil,List.map_eq_flatMap] using cells.append pad (Nat.le_refl _)
  · simp [Interval]

private theorem tablesAt (t : OutputTables) :
    Interval t.start (t.shoff+t.count*64) t.cells := by
  have symbol (p s) : Interval p (p+24) (symbolCells t.names p s) := by
    simp [Interval,symbolCells,symbolRow,Cell.stop,Cell.follows,List.pairwise_cons]
  have sectionHeader (p : Nat) (s : SectionHeader) :
      Interval p (p+64) (s.cells t.nameList p) := by
    simp [Interval,SectionHeader.cells,SectionHeader.row,sectionCells,Cell.stop,Cell.follows,List.pairwise_cons]
  have syms := table (symbolCells t.names) 24 symbol t.symbols t.symoff
  have rows := table (fun p (s : SectionHeader) => s.cells t.nameList p) 64 sectionHeader t.headers t.shoff
  rw [t.header_count] at rows
  have content := (literals t.start t.attributes).append syms t.space
  have names := (content.append (literals t.str (pool t.names)) (Nat.le_refl _)).append
    (literals t.shstr (pool t.nameList)) (Nat.le_refl _)
  have room : t.shstr + (pool t.nameList).length ≤ t.indexStart := by
    unfold OutputTables.indexStart
    omega
  exact (names.append (indexWords t) room).append rows (Nat.le_refl _)

private theorem field_slot {j : Job} (scope : Supported j) (placed : covered j.source (layout j))
    {f : Field} (mem : f ∈ fields j) :
    ∃ s ∈ slots j, s.file ≤ f.file ∧ f.file + f.width ≤ s.fileStop := by
  obtain ⟨a,live,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,hp,owner,initialized,fits⟩ := scope.2.2.2.2.2 a live
  obtain ⟨s,hs,rfl⟩ := slot_for hp
  refine ⟨s,hs,?_⟩
  change s.file ≤ (atId (layout j) a.owner).file + a.offset ∧
    (atId (layout j) a.owner).file + a.offset + a.kind.form.width ≤ s.fileStop
  rw [← owner,address placed hs]
  have pos : 0 < a.kind.form.width := by cases a.kind.form <;> decide
  have nz : s.part.size ≠ 0 := by omega
  simp only [Slot.base,coordinate,ite_eq_right nz,Slot.fileStop,fileSize,initialized,
    Bool.false_eq_true,ite_false]
  omega

/-- Containment comes from input decoding. The layout lookup is exact
because successful resolution excludes repeated block IDs. -/
theorem position {j : Job} (scope : Supported j) (placed : covered j.source (layout j)) :
    Separated j := by
  have left := programsAt j
  have right := tablesAt (outputTables j)
  have bound : headerEnd j ≤ (directory j).body := (up_spec _).1
  have gap : (directory j).body ≤ (outputTables j).start := (Packing.monotone ..).2
  have code :
      (∀ c ∈ (directory j).fill, beginAt j ≤ c.pos ∧ c.stop ≤ fileEnd j ∧
        ∀ a ∈ slots j, a.fileStop ≤ c.pos ∨ c.stop ≤ a.file) ∧
      (directory j).fill.Pairwise Cell.follows := by
    change _ ∧ (ScriptFill.padding (outputs j) (slots j)).Pairwise _
    cases empty : (ScriptFill.data (outputs j)).isEmpty with
    | true =>
      simpa only [directory,ScriptFill.padding,empty,ite_true,beq_self_eq_true] using
        Startup.protected_padding j
    | false =>
      obtain ⟨ordered,apart⟩ := scope.2.1.2.2.2.2.2 empty
      obtain ⟨_,bounds,pairs⟩ := (Cell.ready_iff ..).mp ordered
      exact ⟨fun c m => ⟨(bounds c m).1,(bounds c m).2.2,apart c m⟩,pairs⟩
  have fill : Interval (beginAt j) (fileEnd j) (directory j).fill :=
    ⟨gap,fun c m => ⟨(code.1 c m).1,(code.1 c m).2.1⟩,code.2⟩
  have whole : Interval 0 (directory j).size (directory j).cells :=
    left.append (fill.append right (Nat.le_refl _)) bound
  refine ⟨⟨fun c m => Nat.le_trans (left.2.1 c m).2 bound,
    fun c m => (right.2.1 c m).1,?_,?_⟩,fun c m => (whole.2.1 c m).2,whole.2.2⟩
  · intro f mem
    obtain ⟨s,hs,x,y⟩ := field_slot scope placed mem
    obtain ⟨lo,hi⟩ := file_exact hs
    exact ⟨Nat.le_trans lo x,Nat.le_trans y hi⟩
  · intro c m
    obtain ⟨lo,hi,outside⟩ := code.1 c m
    refine ⟨lo,hi,?_⟩
    intro f mem
    obtain ⟨s,hs,x,y⟩ := field_slot scope placed mem
    exact (outside s hs).imp (Nat.le_trans y) (fun h => Nat.le_trans h x)

/-- The validation check alone implies that the linker can produce an
executable. Each accepted file and the constructed file differ at most
in the bytes left between the required writes. -/
theorem reproducible {r : Request} {b : ByteArray} (ok : check r b = true) :
    ∃ j out, prepare r = .ok j ∧ link r = .ok out ∧ agrees j out b ∧ zeroGaps j out := by
  obtain ⟨j,parsed,valid⟩ := (check_iff ..).mp ok
  have shape := position (supported parsed) valid.2.placed
  obtain ⟨out,built⟩ := (build_iff j).mpr (feasible valid shape)
  exact ⟨j,out,parsed,(link_iff ..).mpr ⟨j,parsed,built⟩,agreement (build_correct built) valid,padding built⟩

theorem generated {r : Request} {b : ByteArray} :
    link r = .ok b ↔ check r b = true ∧ ∀ j, prepare r = .ok j → zeroGaps j b := by
  rw [exact_file]
  constructor
  · rintro ⟨ok,j,parsed,_,gaps⟩
    exact ⟨ok,fun k h => (Except.ok.inj (parsed.symm.trans h)) ▸ gaps⟩
  · rintro ⟨ok,gaps⟩
    obtain ⟨j,parsed,valid⟩ := (check_iff ..).mp ok
    exact ⟨ok,j,parsed,position (supported parsed) valid.2.placed,gaps _ parsed⟩

theorem same_domain (r : Request) :
    (∃ b, check r b = true) ↔ ∃ b, link r = .ok b := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,out,_,built,_⟩ := reproducible ok
    exact ⟨out,built⟩
  · rintro ⟨out,ok⟩
    exact ⟨out,(generated.mp ok).1⟩

end LinkReference.Canonical

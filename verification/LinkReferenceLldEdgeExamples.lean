import LinkReferenceLldEdges

/-! Concrete parts, places and LOADs for the image-edge proof. -/
namespace LldEdges.Examples
open LinkObjects LinkPlan LinkReference

private def obj : LinkResolve.Object := ⟨[],[],[],some 0,[],[],[],[],{}⟩
private def part (id size flags : Nat) (zero : Bool) (name : String) : Part :=
  ⟨⟨obj,id,[],false,false,[],none⟩,size,flags,zero,LinkReserved.ascii name,1,[],0,[],false,none⟩

private def job (parts : List Part) : Job :=
  ⟨⟨⟨[obj],[],.lazy⟩,parts.map (·.block),[1],false,[]⟩,parts,⟨1,1,0,1,0,0,none⟩,{},[],none⟩

private def load (addr off file mem flags : Nat) : Program :=
  ⟨⟨1,off,addr,file,mem⟩,flags,4096,addr⟩

private def text := part 1 33 6 false ".text"
private def data := part 2 3 3 false ".data"
private def bss := part 3 5 3 true ".bss"
def full := job [text,data,bss]

private theorem fullParts (p : Part → Prop) :
    (∀ x ∈ full.parts, p x) ↔ p text ∧ p data ∧ p bss := by
  change (∀ x ∈ [text,data,bss], p x) ↔ _
  simp only [List.forall_mem_singleton, List.forall_mem_cons]

private theorem storedParts (p : Part → Prop) :
    (∀ x ∈ (job [text,data]).parts, p x) ↔ p text ∧ p data :=
  List.forall_mem_cons.trans (and_congr_right fun _ => List.forall_mem_singleton)

-- Compute the script's section-name matches once for all layouts.
private theorem dataName : Named.outputName data.name ≠ LinkReserved.ascii ".bss" := by decide +kernel
private theorem bssName : Named.outputName bss.name = LinkReserved.ascii ".bss" := by decide +kernel

/-- GNU ld and LLD on the same three sections (image_edges.py, gap).
In the GNU file the LOAD includes three bytes of trailing padding. -/
theorem gnu :
    Holds full [⟨1,0x401000,0x1000⟩,⟨2,0x402000,0x2000⟩,⟨3,0x402100,0x2003⟩]
      [load 0x400000 0 232 232 4,load 0x401000 0x1000 33 33 5,load 0x402000 0x2000 3 264 6]
      ⟨0x401021,0x402003,0x402100,0x402108⟩ := by
  constructor <;> simp only [Named.Divides, fullParts, dataName, bssName] <;> decide +kernel

def places : Layout := [⟨1,0x201158,0x158⟩,⟨2,0x202179,0x179⟩,⟨3,0x202200,0x17c⟩]
def loads := [load 0x200000 0 344 344 4,load 0x201158 0x158 33 33 5,load 0x202179 0x179 3 140 6]
private def code : Section := ⟨0x201158,33,true,false,false,false⟩
private def bytes : Section := ⟨0x202179,3,false,true,false,false⟩
private def zeros : Section := ⟨0x202200,5,false,true,true,true⟩
def image := [code,bytes,zeros]
def names : Names := ⟨some 0x202200,some 0x20217c,false⟩

theorem placed : Placed full places image := by
  constructor
  · decide +kernel
  · simp only [fullParts, dataName, bssName]
    decide +kernel

theorem ordinary : Ordinary full loads image names := by constructor <;> decide +kernel

theorem gap : Holds full places loads ⟨0x201179,0x20217c,0x202200,0x202205⟩ := by
  exact edges placed ordinary

/-- Moving the cut even one byte into stored data or BSS fails. -/
example : ¬Named.Divides full places loads 0x20217b ∧ ¬Named.Divides full places loads 0x202201 := by
  constructor <;> simp only [Named.Divides, fullParts, dataName, bssName] <;> decide +kernel

/-- A bare link has no writable LOAD. The retained empty descriptions
still supply both data names. Bald takes the unrounded last contents. -/
theorem bare :
    Holds (job [text]) [⟨1,0x201158,0x158⟩] (loads.take 2)
      ⟨0x201179,0x202179,0x202179,0x201179⟩ := by
  apply edges (image := [code]) (names := ⟨some 0x202179,some 0x202179,false⟩)
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel

/-- Padding behind the code does not move etext. The address of the
empty BSS statement moves _end only if prep selects end_at_bss. -/
private def padded := [load 0x200000 0 344 344 4,load 0x201158 0x158 168 168 5,
  load 0x202179 0x1179 3 135 6]
private def paddedPlaces : Layout := [⟨1,0x201158,0x158⟩,⟨2,0x202179,0x1179⟩]

theorem padding :
    Holds (job [text,data]) paddedPlaces padded ⟨0x201179,0x20217c,0x202200,0x20217c⟩ ∧
    Holds (job [text,data]) paddedPlaces padded ⟨0x201179,0x20217c,0x202200,0x202200⟩ := by
  have placedBoth : Placed (job [text,data]) paddedPlaces [code,bytes] := by
    constructor
    · decide +kernel
    · simp only [storedParts, dataName]
      decide +kernel
  constructor
  · apply edges placedBoth (names := ⟨some 0x202200,some 0x20217c,false⟩)
    constructor <;> decide +kernel
  · apply edges placedBoth (names := ⟨some 0x202200,some 0x20217c,true⟩)
    constructor <;> decide +kernel

/-- No .bss lookup gives zero, and the file cursor is used in the
absence of both .data1 and .data. -/
example : values [code] ⟨none,none,false⟩ = ⟨0x201179,0x201179,0,0x201179⟩ := by decide +kernel

private def baldPlaces : Layout := [⟨1,0x201000,0x1000⟩,⟨2,0x202000,0x2000⟩,⟨3,0x202100,0x2003⟩]
private def baldLoads (mem : Nat) :=
  [load 0x200000 0 344 344 4,load 0x201000 0x1000 33 33 5,load 0x202000 0x2000 3 mem 6]
private def baldCode := {code with addr := 0x201000}
private def baldData := {bytes with addr := 0x202000}

/-- Bald's LLD mode, case tail. Alignment of an empty NOBITS after
.bss extends the writable LOAD to 0x202200, leaving _end behind. -/
theorem tailGap : Holds full baldPlaces (baldLoads 512) ⟨0x201021,0x202003,0x202100,0x202105⟩ := by
  apply edges (image := [baldCode,baldData,{zeros with addr := 0x202100}])
    (names := ⟨some 0x202100,some 0x202003,false⟩)
  · constructor
    · decide +kernel
    · simp only [fullParts, dataName, bssName]
      decide +kernel
  · constructor <;> decide +kernel

/-- Case missing. No unrestricted Edges theorem is possible when the
lookup yields zero despite the presence of writable stored bytes. -/
theorem missing :
    ¬Holds (job [text,data]) (baldPlaces.take 2) (baldLoads 3)
      (values [baldCode,baldData] ⟨none,some 0x202003,false⟩) := by
  intro h
  exact (show ¬Named.Divides (job [text,data]) (baldPlaces.take 2) (baldLoads 3) 0 from
    by simp only [Named.Divides, storedParts, dataName] <;> decide +kernel) h.bss.1

#print axioms missing
#print axioms tailGap
#print axioms padding
#print axioms bare
#print axioms gnu
#print axioms gap
end LldEdges.Examples

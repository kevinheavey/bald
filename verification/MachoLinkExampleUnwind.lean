import MachoLinkExampleParts

/-! What the unwinder reads in the image of the small link. -/
open MachoLink CoreLink MachoLink.Meaning MachoLink.Runtime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
namespace MachoLink.Small

/-- `__eh_frame` in the file. -/
def ehTable : Runtime.Table := ⟨1232,4294968528,176⟩
def frames_ : CoreLink.Result (List Frames.Record) := do return (← Tables.read image (← contents_).header).frames
written frames : List Frames.Record := value frames_
/-- What the unwinder reads. -/
noncomputable def tables : Tables := ⟨some ⟨image,⟨1412,4294968708,116⟩,4294967296,28,3,40,1,44,2⟩,frames,4⟩
theorem table : Tables.read image contents.header = .ok tables := by by_kernel

written walkMain : Array Frames.Record := value (Frames.walk image ehTable 1328 1232 [] #[])
written walkWork : Array Frames.Record := value (Frames.walk image ehTable 1408 1328 [] #[])
theorem walkedMain : Frames.walk image ehTable 1328 1232 [] #[] = .ok walkMain := by by_kernel
theorem walkedWork : Frames.walk image ehTable 1408 1328 [] #[] = .ok walkWork := by by_kernel

theorem ehPlace : ∃ s, contents.header.section? "__TEXT" "__eh_frame" = .ok (some s) ∧ Runtime.Table.read image s = .ok ehTable := ⟨contents.header.sections[2]!,by by_kernel,by by_kernel⟩
theorem unwindPlace : ∃ s, contents.header.section? "__TEXT" "__unwind_info" = .ok (some s) ∧ Runtime.Table.read image s = .ok ⟨1412,4294968708,116⟩ := ⟨contents.header.sections[4]!,by by_kernel,by by_kernel⟩
theorem image_size : image.size = 8572 := Quote.file_size _ _

/-! The rows that the claim's check reports are those of the table. -/
theorem rows_all : ∀ x ∈ tables.compact, x.all = contents.unwind.map fun r => some { r with found := { r.found with program := none } } := by decide +kernel
theorem frames_apart : ∀ o ∈ tables.frames.map (·.frame), ∀ f ∈ o, ∀ q ∈ tables.frames.map (·.frame), ∀ g ∈ q, f = g ∨ f.stop ≤ g.start ∨ g.stop ≤ f.start := by decide +kernel
theorem reported : tables.Reported x.rows.toList := by
  have rows_ : x.rows.toList = contents.unwind := rfl
  rw [rows_]
  refine ⟨fun f hf g hg pc a b => ?_,fun y hy r hr other => ?_,fun y hy r hr same => ?_,fun no => ?_⟩
  · simp only [Frames.Frame.covers,Bool.and_eq_true,decide_eq_true_eq] at a b
    rcases frames_apart _ hf f rfl _ hg g rfl with same | far | far
    · exact same
    · omega
    · omega
  · rw [rows_all y hy] at hr
    have : ∀ o ∈ contents.unwind.map (fun r => some { r with found := { r.found with program := none } }), ∀ r ∈ o, mode r.found.encoding ≠ tables.dwarf → r ∈ contents.unwind := by decide +kernel
    exact this _ hr r rfl other
  · rw [rows_all y hy] at hr
    have : ∀ o ∈ contents.unwind.map (fun r => some { r with found := { r.found with program := none } }), ∀ r ∈ o, mode r.found.encoding = tables.dwarf →
        r.found.encoding%2^24 ≠ 0 ∧ ∃ g ∈ Frames.lookup tables.frames (r.found.encoding%2^24) r.found.start, g.start = r.found.start ∧ ⟨g.found r.found.encoding,min r.stop g.stop⟩ ∈ contents.unwind := by decide +kernel
    obtain ⟨some_,g,look,start,there⟩ := this _ hr r rfl same
    exact ⟨g,look,start,there,fun zero => absurd zero some_⟩
  · exact absurd no (by decide +kernel)

/-! What the records say of the functions -/
theorem owners : ∀ r ∈ tables.frames, ∀ g ∈ r.frame, ∃ f ∈ link.pieces.functions.toList, f.length ≠ 0 ∧ g.stop = g.start+f.length ∧ found.spot (f.piece,f.offset) = some g.start := by decide +kernel
theorem owned_ : ∀ f ∈ link.pieces.functions.toList, f.length ≠ 0 → ∀ start ∈ found.spot (f.piece,f.offset), (f.frame = none → f.encoding ≠ 0) ∧ ∃ r ∈ tables.frames, ∃ g ∈ r.frame, g.start = start := by decide +kernel
theorem says_same : ∀ f ∈ link.pieces.functions.toList, f.length ≠ 0 → ∀ start ∈ found.spot (f.piece,f.offset), ∀ y ∈ f.frame, ∀ r ∈ tables.frames, ∀ g ∈ r.frame, g.start = start →
    Link.Padded y.2 g.program ∧ g.lsda = f.lsda.bind found.spot ∧ f.personality = none ∧ g.personality = none := by decide +kernel
#print axioms table
#print axioms walkedMain
#print axioms walkedWork
#print axioms reported
#print axioms owners
#print axioms owned_
#print axioms says_same
end MachoLink.Small

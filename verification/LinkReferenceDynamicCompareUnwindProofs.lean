import LinkReferenceDynamicCompareUnwind
import LinkReferenceDynamicCompareCodeProofs
import LinkReferenceFrameRules

/-! A verified placement can have its own text address, load bias,
frame order and generated stubs. Compare at function-relative PCs. -/
namespace LinkReference.Dynamic.Compare.Unwind
open Relr.Dynamic LinkObjects.Unwind
open Frames (Live)

variable {j : Job} {b : ByteArray} {g : Group j b}
  {fs : List Live} {base : Nat} {libs : List ByteArray} {f : Live}

/-- No eager relocation or lazy dispatch writes either unwind table. -/
theorem Scan.unchanged (a : Scan g fs base)
    {s : Frames.Stream.Regions} (reg : s ∈ a.image.regions)
    {t : Relr.Elf.Table} (table : t ∈ [s.frame,s.index]) (calls : List Relr.Dynamic.Request) :
    Relr.Store.read (g.after g.main calls).mem t.address t.size =
      Relr.Store.read g.main.mem t.address t.size := by
  have live := (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 calls).1
  apply List.map_congr_left
  intro i hi
  have inside := List.mem_range.mp hi
  apply live.outside
  intro r m
  have h := a.stable s reg t table r m
  omega

/-- Account for every index hit. The extra entry, if present, points
to the verified procedure linkage table. -/
theorem Scan.coverage (a : Scan g fs base) {pc bias : Nat} (lo : bias ≤ pc) (s : Span) :
    (∃ r, search a.image.tables.index (pc-bias) = some r ∧ r.span = s) ↔
    ((∃ f ∈ fs, (move base f).span = s) ∨ (∃ f ∈ a.extra, f.span = s)) ∧
      Contains ⟨bias+s.start,s.size⟩ pc := by
  rw [a.correct.1.coverage]
  simp only [List.map_append,List.mem_append,List.map_map,List.mem_map,
    Function.comp_apply,Option.mem_toList]
  apply and_congr_right
  intro _
  simp only [Contains]
  omega

theorem Scan.rule (a : Scan g fs base) (mem : f ∈ fs) {i : Nat} (inside : i < f.span.size)
    (bias : Nat) :
    let pc := bias+base+f.span.start+i
    Frames.Stream.rules b a.image.tables.index (pc-bias) =
      (Frames.Cfa.program f.instructions).bind (fun ops => Frames.Cfa.lookup ops f.span.size i) := by
  have m : move base f ∈ fs.map (move base) ++ a.extra.toList :=
    List.mem_append_left _ (List.mem_map_of_mem mem)
  dsimp only
  rw [show bias+base+f.span.start+i-bias = base+f.span.start+i by omega]
  exact a.correct.rule m inside

/-- The common row exists even if the two lookup PCs and FDE addresses
are all different. Specializing to caller SP and RIP works for any
register and stack snapshot. -/
theorem sameRules (a : Agreement j b libs) (mem : f ∈ a.frames)
    {i : Nat} (inside : i < f.span.size) (first second : Nat) :
    let left := first+a.a+f.span.start+i
    let right := second+a.z+f.span.start+i
    ∃ r, Frames.Stream.rules a.reference a.lean.image.tables.index (left-first) = some r ∧
      Frames.Stream.rules b a.other.image.tables.index (right-second) = some r := by
  obtain ⟨_,_,_,ok⟩ := a.scope.2.2
  obtain ⟨_,_,ops,parsed,valid⟩ := ok f mem
  obtain ⟨s,run⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨x,_,found,_⟩ := Frames.Cfa.selected run inside
  change Frames.Cfa.program f.instructions = some ops at parsed
  exact ⟨x.2,(a.lean.rule mem inside first).trans (by rw [parsed]; exact found),
    (a.other.rule mem inside second).trans (by rw [parsed]; exact found)⟩

theorem called (a : Agreement j b libs) {i : Nat} {op : Operand}
    (row : (operands j)[i]? = some op) :
    ∃ f, Code.Enters a.left op f ∧ Code.Enters a.right op f := by
  have ne : operands j ≠ [] := by intro e; simp [e] at row
  have other : operands (alternative j libs) ≠ [] := ne
  have l : Code.observe a.left = .ok a.functions := by simpa [targets,ne] using a.leanCalls
  have r : Code.observe a.right = .ok a.functions := by simpa [targets,other] using a.otherCalls
  exact Code.sameFunction ⟨a.toIndependent,a.functions,l,r⟩ row

end LinkReference.Dynamic.Compare.Unwind

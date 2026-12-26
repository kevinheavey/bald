import SystemLinkMeaning
import ShortImageProofs

/-! The resolver condition of Stage.contents for static x86-64 executables.
The input restriction makes the set of permitted addends empty. The output
restriction concerns the bytes between the startup bounds, even if a writer
introduced a relocation with no corresponding input. -/
namespace SystemLink.Meaning.DriverNoResolvers
open Std Case

def NoIFunc (p : Selection) : Prop :=
  ∀ obj ∈ p.link.source.files, ∀ sym ∈ obj.symbols, sym.kind ≠ 10

private theorem ordinary (p : Selection) (h : NoIFunc p) (i j : Nat) :
    p.link.source.files[i]!.symbols[j]!.kind ≠ 10 := by
  by_cases hi : i < p.link.source.files.size
  · rw [getElem!_pos p.link.source.files i hi]
    by_cases hj : j < p.link.source.files[i].symbols.size
    · rw [getElem!_pos p.link.source.files[i].symbols j hj]
      exact h _ (Array.getElem_mem hi) _ (Array.getElem_mem hj)
    · rw [getElem!_neg p.link.source.files[i].symbols j hj]
      decide
  · rw [getElem!_neg p.link.source.files i hi]
    have hj : ¬ j < (default : ObjectFile).symbols.size := Nat.not_lt_zero j
    rw [getElem!_neg (default : ObjectFile).symbols j hj]
    decide

/-- A global key can point into a different object. Follow its owner before
checking the type. A shared definition cannot supply an inside address. -/
theorem inside {p : Selection} (h : NoIFunc p) {k g n off : Nat}
    (at_ : p.link.place k = .inside g n off) : p.plan.kind k ≠ 10 := by
  have lib : p.plan.libraryRow k = none := by
    unfold Plan.libraryRow
    change (match p.link.place k with
      | .shared l i => some p.link.source.libraries[l]!.symbols[i]!
      | _ => none) = none
    rw [at_]
  unfold Plan.kind
  rw [lib]
  simp only [Selection.plan]
  split
  · contradiction
  · rename_i i sym defn _
    unfold Linkage.definition at defn
    split at defn
    · split at defn
      · cases defn
        exact ordinary p h _ _
      · contradiction
    · cases defn
      exact ordinary p h _ _
  · decide

theorem iff_no_indirect {c : Case} (h : NoIFunc c.program) :
    c.resolvers = true ↔ ∀ e ∈ c.view.entries, c.view.machine.request e.code ≠ some .indirect := by
  unfold Case.resolvers
  rw [List.all_eq_true]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rw [Bool.or_eq_true,bne_iff_ne,HashSet.contains_ofList,List.contains_eq_mem,decide_eq_true_eq]
  refine or_iff_left ?_
  simp only [List.mem_flatMap,List.mem_filterMap]
  rintro ⟨f,_,j,_,found⟩
  split at found
  · contradiction
  rename_i kind
  split at found
  · rename_i g n off at_
    exact inside h at_ (by simpa [Case.plan] using kind)
  · contradiction

private theorem indirect_iff (code : Nat) :
    Machine.x86.request code = some .indirect ↔ code = 37 := by
  constructor
  · unfold Machine.request
    split
    · simp
    · intro found
      have hit := List.find?_some found
      exact (beq_iff_eq.mp hit).symm
  · rintro rfl
    decide

/-- Exclude R_X86_64_IRELATIVE by the low half of r_info at every mapped
startup record. This permits padding and does not assume an empty view. -/
def NoResolverRows (b : ByteArray) (v : View) (first last : Nat) : Prop :=
  ∀ off, Relr.Mapping.mapRange v.segments b.size first (last-first) = some off →
    ∀ i < (last-first)/24, Short.num b (off+24*i+8) 8 % 2^32 ≠ 37

theorem read_iff {f : File} {b : ByteArray} {first last : Nat}
    (opened : File.open b (some (first,last)) = .ok f) :
    (∀ e ∈ f.view.entries, f.view.machine.request e.code ≠ some .indirect) ↔
      NoResolverRows b f.view first last := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  obtain ⟨r,s⟩ := Short.view_reads read
  change (∀ e ∈ v.entries, v.machine.request e.code ≠ some .indirect) ↔ NoResolverRows b v first last
  rw [r.machine]
  rcases s.entries with ⟨rfl,empty⟩ | ⟨_,off,mapped,rows⟩
  · simp [empty,NoResolverRows]
  rw [rows]
  simp only [NoResolverRows,mapped,Option.some.injEq,forall_eq',ne_eq,indirect_iff]
  constructor
  · intro ok i hi code
    apply ok ⟨Short.num b (off+24*i) 8,37,Short.num b (off+24*i+8) 8 / 2^32,
      Short.num b (off+24*i+16) 8⟩ _ rfl
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,by simp [code]⟩
  · intro no e mem
    obtain ⟨i,hi,found⟩ := List.mem_filterMap.mp mem
    by_cases zero : Short.num b (off+24*i+8) 8 % 2^32 = 0
    · simp only [zero,beq_self_eq_true,ite_true,reduceCtorEq] at found
    rw [ite_eq_right (fun eq => zero (beq_iff_eq.mp eq))] at found
    cases found
    exact no i (List.mem_range.mp hi)

/-- The absence of resolver records suffices even if some input has an
IFUNC. In particular, equal startup bounds suffice for any selection. -/
theorem resolvers {c : Case} {b : ByteArray} {first last : Nat}
    (range : c.places.startup = some (first,last))
    (opened : File.open b c.places.startup = .ok c.file)
    (rows : NoResolverRows b c.view first last) : c.resolvers = true := by
  rw [range] at opened
  refine List.all_eq_true.mpr fun e mem => ?_
  rw [Bool.or_eq_true]
  exact (.inl (bne_iff_ne.mpr ((read_iff opened).mpr rows e mem)))

/-- For the IFUNC-free selection used by Means the byte restriction is
also necessary. Growing the set of retained sections leaves owners alone. -/
theorem startup_iff {p : Selection} {w : Places} {f : File} {b : ByteArray} {first last : Nat}
    (extra : List Section) (inputs : NoIFunc p) (range : w.startup = some (first,last))
    (opened : File.open b w.startup = .ok f) :
    Case.resolvers ⟨p.grown extra,w,f⟩ = true ↔ NoResolverRows b f.view first last := by
  rw [range] at opened
  exact (iff_no_indirect (c := ⟨p.grown extra,w,f⟩) inputs).trans (read_iff opened)

end SystemLink.Meaning.DriverNoResolvers

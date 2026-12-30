import CodeFill
import ImageStageRoutines

/-! `.init` and `.fini` are functions made of pieces from several files, and control runs through the gaps between them. On x86-64, Bald fills these with whole no-ops, also in LLD
mode, which has traps in the gaps of all other code (`traps`). So the condition `startup routines` of the claim holds if the pieces lie in the order of the inputs and the loader
finds both functions. -/
open Aeneas Aeneas.Std Result bald_elf_code_fill
open LinkObjects.StartupAudit (nops)
open CodeFill (padding long)
open SystemLink.Meaning (Case)
open SystemLink.Meaning.Case (idle inTurn)
namespace CodeFillRoutines

/-- One no-op in front changes nothing. -/
theorem skip (n : Nat) {x : List Nat} (mem : x ∈ nops) (rest : List Nat) : idle (n+1) (x ++ rest) = idle n rest := by
  simp only [nops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [idle,List.dropWhile]

theorem nothing (n : Nat) : idle n [] = true := by cases n <;> rfl

/-- The claim accepts any number of no-ops. -/
theorem run : ∀ (xs : List (List Nat)) (_ : ∀ x ∈ xs, x ∈ nops) (n : Nat) (_ : xs.length ≤ n), idle n xs.flatten = true
  | [], _, n, _ => nothing n
  | x :: xs, all, n+1, few => by
    rw [List.flatten_cons,skip n (all x List.mem_cons_self)]
    exact run xs (fun y m => all y (List.mem_cons_of_mem _ m)) n (Nat.le_of_succ_le_succ few)

/-- What Bald writes into a gap is a number of no-ops. -/
theorem pieces (n : Nat) : ∃ xs : List (List Nat), padding n = xs.flatten ∧ (∀ x ∈ xs, x ∈ nops) ∧ xs.length ≤ n := by
  have last : ∀ k < 10, nops.getD k [] ∈ nops := by decide
  have ten : long ∈ nops := by decide
  unfold padding
  by_cases whole : n % 10 = 0
  · refine ⟨List.replicate (n/10) long,by simp [whole],fun x m => (List.eq_of_mem_replicate m) ▸ ten,?_⟩
    rw [List.length_replicate]; omega
  · refine ⟨List.replicate (n/10) long ++ [nops.getD (n%10-1) []],by simp [whole],fun x m => ?_,?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact (List.eq_of_mem_replicate m) ▸ ten
      · exact (List.mem_singleton.mp m) ▸ last _ (by omega)
    · rw [List.length_append,List.length_replicate,List.length_singleton]; omega

/-- The two functions that the loader calls. -/
def Routine (title : Slice Std.U8) : Prop := title.val.map (·.val) = [46,105,110,105,116] ∨ title.val.map (·.val) = [46,102,105,110,105]

theorem same {s : Slice Std.U8} {n : Std.Usize} (size : Slice.len s = n) (a : Std.Array Std.U8 n) :
    core.intrinsics.slice_prefix_mismatch s a.to_slice n = ok (if s.val.map (·.val) = a.val.map (·.val) then 0#i32 else 1#i32) := by
  have same : s.val.map (·.val) = a.val.map (·.val) ↔ s.val = a.val := List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)
  have len : s.val.length = n.val := by rw [← size]; simp
  unfold core.intrinsics.slice_prefix_mismatch
  simp [Slice.length,len,Array.val_to_slice,List.take_of_length_le len.le,List.take_of_length_le (le_of_eq a.property),same]

/-- They get no traps, in either mode. -/
theorem spared {title : Slice Std.U8} (routine : Routine title) (lld : Bool) : traps lld title = ok false := by
  have size : Slice.len title = 5#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val,Slice.length,← List.length_map (f := (·.val))]
    rcases routine with h | h <;> rw [h] <;> rfl
  unfold traps
  cases lld with
  | false => rfl
  | true =>
    simp only [ite_true,size,lift,bind_ok,same size]
    rcases routine with h | h <;> rw [h] <;> simp [Array.make] <;> exact (Straight.pass (x := true) rfl _).trans rfl

/-- **Bald fills the gaps of `.init` and `.fini` with no-ops**, which the claim accepts. -/
theorem falls {title : Slice Std.U8} (routine : Routine title) (lld : Bool) (gap : Slice Std.U8) (at_ : Std.U64) :
    ∃ out : Slice Std.U8, (do let t ← traps lld title; code_fill_for .X86_64 t gap at_) = ok out ∧ out.val.length = gap.val.length ∧
      idle gap.val.length (out.val.map (·.val)) = true := by
  obtain ⟨out,fill,is⟩ := CodeFill.filled .X86_64 (.inl rfl) gap at_
  refine ⟨out,by rw [spared routine lld,bind_ok]; exact fill,?_,?_⟩
  · have := congrArg List.length is
    rwa [List.length_map,CodeFill.padding_length] at this
  · obtain ⟨xs,all,each,few⟩ := pieces gap.val.length
    rw [is,all]; exact run xs each _ few

/-- The loader finds the function by its tag. The startup code of a static program calls it by name. -/
def Called (c : Case) (tag : Nat) (symbol : String) : Prop :=
  c.places.startup.isSome = true ∨ c.view.tags.isEmpty = true ∨ match (c.link.source.index[symbol]?).filter fun k => !(c.place k matches .missing | .shared ..), c.view.tags.lookup tag with
    | some k, some a => c.begins k a = true
    | none, none => True
    | _, _ => False

/-- One of the functions in the finished file: its pieces are in the order of the inputs, with nothing but no-ops between two of them, and the tag for the loader leads to its start. -/
structure Laid (c : Case) (title : String) (tag : Nat) (symbol : String) : Prop where
  parts : ∃ ps, c.parts (·.«name» == title) = some ps ∧ inTurn c.ordered ps = true ∧
    ∀ x ∈ ps.zip (ps.drop 1), let stop := x.1.2+(c.data x.1.1).size
      stop ≤ x.2.2 ∧ ∃ p, c.near stop (x.2.2-stop) = some p ∧ idle (x.2.2-stop) ((List.range (x.2.2-stop)).map fun n => Relr.Elf.bytes c.bytes (p+n)) = true
  called : Called c tag symbol

/-- **The condition `startup routines`.** -/
theorem routines {c : Case} (init : Laid c ".init" 12 c.options.init) (fini : Laid c ".fini" 13 c.options.fini) : c.routines = true := by
  have one : ∀ {title tag symbol}, Laid c title tag symbol → (match c.parts (·.«name» == title) with
      | none => false
      | some parts => inTurn c.ordered parts && ((parts.zip (parts.drop 1)).all fun ((i,a),(_,b)) =>
          let stop := a+(c.data i).size
          stop ≤ b && ((c.near stop (b-stop)).any fun p => idle (b-stop) ((List.range (b-stop)).map fun n => Relr.Elf.bytes c.bytes (p+n)))) &&
        let own := (c.link.source.index[symbol]?).filter fun k => !(c.place k matches .missing | .shared ..)
        c.places.startup.isSome || c.view.tags.isEmpty || match own, c.view.tags.lookup tag with
          | some k, some a => c.begins k a
          | none, none => true
          | _, _ => false) = true := by
    rintro title tag symbol ⟨⟨ps,are,order,gaps⟩,called⟩
    rw [are]
    simp only [Bool.and_eq_true,order,true_and,List.all_eq_true,Bool.or_eq_true]
    refine ⟨fun x m => ?_,?_⟩
    · obtain ⟨le,p,near,quiet⟩ := gaps x m
      rw [near]
      simp only [decide_eq_true_eq,Option.any_some]
      exact ⟨le,quiet⟩
    · rcases called with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · refine .inr ?_
        split at h <;> first | exact h | rfl | exact h.elim
  unfold Case.routines
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  exact Bool.and_eq_true_iff.mpr ⟨one init,one fini⟩

/-- **The condition holds for a layout that meets its own**, `startup routines` of `LayoutResult.conditions`, if no-ops fill the gaps between the pieces. 122 keeps all pieces, and
124 writes the tags for the loader. -/
theorem joined {c : Case} {kept : SystemLink.Meaning.Section → Bool} {x : SystemLink.Stages.LayoutInput} {l : SystemLink.Stages.LayoutResult} {more : List (Nat × Nat)} (laid : SystemLink.Stages.Laid c kept x l more)
    (there : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → c.program.atoms[i]!.data.«name» ∈ [".init",".fini"] → i ∈ SystemLink.Stages.placed c.program kept)
    (orderly : ∀ i j, i < c.program.atoms.size → j < c.program.atoms.size → c.program.atoms[i]!.file = c.program.atoms[j]!.file →
      (i < j ↔ c.program.atoms[i]!.data.index < c.program.atoms[j]!.data.index))
    (gaps : ∀ t ∈ [".init",".fini"], ∀ ps, c.parts (·.«name» == t) = some ps → ∀ y ∈ ps.zip (ps.drop 1), let stop := y.1.2+(c.data y.1.1).size
      ∃ p, c.near stop (y.2.2-stop) = some p ∧ idle (y.2.2-stop) ((List.range (y.2.2-stop)).map fun n => Relr.Elf.bytes c.bytes (p+n)) = true)
    (init : Called c 12 c.options.init) (fini : Called c 13 c.options.fini) : c.routines = true := by
  have parts : ∀ t ∈ [".init",".fini"], ∃ ps, c.parts (·.«name» == t) = some ps ∧ inTurn c.ordered ps = true ∧
      ∀ y ∈ ps.zip (ps.drop 1), let stop := y.1.2+(c.data y.1.1).size
        stop ≤ y.2.2 ∧ ∃ p, c.near stop (y.2.2-stop) = some p ∧ idle (y.2.2-stop) ((List.range (y.2.2-stop)).map fun n => Relr.Elf.bytes c.bytes (p+n)) = true := by
    intro t mem
    obtain ⟨ps,are,order,next⟩ := SystemLink.Stages.routine_parts laid mem (fun i lt size is => there i lt size (is ▸ mem)) orderly
    exact ⟨ps,are,order,fun y my => ⟨next y my,gaps t mem ps are y my⟩⟩
  exact routines ⟨parts _ (by simp),init⟩ ⟨parts _ (by simp),fini⟩

#print axioms falls
#print axioms joined
end CodeFillRoutines

import ReturnsCopies
import ReturnsNames

/-! The table of short section sizes, which later steps read in place of the headers. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

theorem read_ok {T : Type} {s : Slice T} {i : Std.Usize} {x} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    simpa using eq

/-- What is kept of a section's size: itself, or the mark that the header has it. -/
def shortened (x : Shdr) : Nat := if x.sh_size.val < 2^16 then x.sh_size.val else 65535

/-- The short sizes are those of the headers, in order. -/
theorem sizes_yields {headers : Slice Shdr} {out : Slice Std.U16} (len : out.val.length = headers.val.length) :
    Yields (bald_input_facts.section_sizes.SectionSizes.record (σ := σ) headers out) fun r =>
      r.1.sizes.val.map (·.val) = headers.val.map shortened := by
  unfold bald_input_facts.section_sizes.SectionSizes.record
  obtain ⟨p,a,pointer,number⟩ := Quiet.address (σ := σ) headers
  refine Yields.step ⟨p,pointer⟩ fun q again => ?_
  cases same (pointer.symm.trans again)
  refine Yields.step ⟨a,number⟩ fun _ _ => ?_
  have same_len : out.len = headers.len := UScalar.eq_of_val_eq len
  refine Yields.either (fun no => by simp [same_len] at no) fun _ => ?_
  refine Yields.next (Q := fun s : Slice Std.U16 => s.val.map (·.val) = headers.val.map shortened) ?_ fun s _ is => Yields.value is
  unfold bald_input_facts.section_sizes.SectionSizes.record_loop
  refine Yields.loops (fun x => x.1.end.val = headers.val.length ∧ x.1.start.val ≤ headers.val.length ∧ x.2.val.length = headers.val.length ∧
      (x.2.val.take x.1.start.val).map (·.val) = (headers.val.take x.1.start.val).map shortened)
    (fun x => headers.val.length - x.1.start.val) ?_ _ ⟨rfl,Nat.zero_le _,len,by simp⟩
  rintro ⟨it,s⟩ ⟨stop,le,size,filled⟩
  dsimp only at stop le size filled ⊢
  unfold bald_input_facts.section_sizes.SectionSizes.record_loop.body
  refine Yields.step range_next_returns fun r run => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done_⟩ | ⟨rfl,lt,stop',next⟩ := ParseRun.range_ok run
  · refine Yields.value ?_
    dsimp only
    rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at filled
    exact filled
  have inside : it.start.val < headers.val.length := by omega
  refine Yields.step (slot_there inside) fun x at_ => ?_
  refine Yields.step ⟨_,rfl⟩ fun r converted => Yields.step ⟨_,rfl⟩ fun n chosen => ?_
  have is : n.val = shortened x := by
    cases same converted
    cases same chosen
    unfold shortened
    split
    · simp [core.result.Result.unwrap_or]
    · show core.num.U16.MAX.val = 65535
      decide
  refine Yields.step (store_returns (by omega)) fun s' stored => Yields.value ⟨⟨by rw [stop',stop],by dsimp only; omega,?_,?_⟩,by dsimp only; omega⟩
  · rw [(slot_ok stored).2]; simpa using size
  · have at_ := read_ok at_
    dsimp only
    rw [(slot_ok stored).2,next,List.take_add_one,List.take_add_one,List.map_append,List.map_append,at_]
    simp [List.take_set,size,inside,is,List.set_eq_of_length_le,filled]

@[returns ↓] theorem section_sizes_returns {st headers} : Returns (section_sizes (σ := σ) st headers) := by
  unfold section_sizes
  unfold bald_input_storage.LinkStorage.slice
  refine step value fun s made => ?_
  cases same made
  exact (Yields.next (sizes_yields (σ := σ) (by simp)) fun _ _ _ => Yields.value (P := fun _ => True) trivial).returns

#print axioms sizes_yields
end bald_input_parse

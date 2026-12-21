import LinkBatchChecked

/-! The occurrence stores an absolute ELF symbol number. The key
array instead uses the zero-based position within the global suffix.
Check the host addition and the truncating cast for every active row. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

def symbolIndex (r : Request) (x : InputRow) : Result Std.U32 :=
  match inputHeader r x.file with
  | none => fail .panic
  | some (_,first) => do
    let pos ← Keys.hostIndex first + Keys.hostIndex x.index
    ok (UScalar.cast .U32 pos)

def PhysicalSlot (r : Request) (x : InputRow) (pos : Std.U32) :=
  ∃ ms b f, r.members = .ok ms ∧ (r.regular ++ ms)[x.file]? = some b ∧
    readInfoAs 8 1 b = .ok f ∧ pos.val = firstNonlocal f + x.index ∧
    readName b f pos.val = ok x.spelling ∧ symbolAt x.file f pos.val = x.spelling.query

private theorem absolute (first i : Nat) (small : first + i < 2^32) :
    ∃ pos : Std.Usize, Keys.hostIndex first + Keys.hostIndex i = ok pos ∧
      (UScalar.cast .U32 pos).val = first + i := by
  have room : first + i ≤ Std.Usize.max := by
    rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have a := Keys.host_index (show first ≤ Std.Usize.max by omega)
  have b := Keys.host_index (show i ≤ Std.Usize.max by omega)
  obtain ⟨pos,call,value⟩ := Keys.returned (UScalar.add_spec (x := Keys.hostIndex first)
    (y := Keys.hostIndex i) (by rw [a,b,UScalar.max_USize_eq]; exact room))
  exact ⟨pos,call,by rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,value,a,b,
    Nat.mod_eq_of_lt small]⟩

theorem absolute_slot {r : Request} {j : Job} (ready : prepare r = .ok j)
    (host : Binding.InMemory r) {x : InputRow} (mem : x ∈ activeRows r j) :
    ∃ pos, symbolIndex r x = ok pos ∧ PhysicalSlot r x pos := by
  obtain ⟨o,live,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) live with cmd | ⟨idx,b,f,atFile,read,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    simp [rowsOf,LinkOptions.command] at here
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,atFile⟩)
  simp only [rowsOf,decl.fileSlot,inputNames,archive,atFile,read] at here
  obtain ⟨⟨y,i⟩,atRow,rfl⟩ := List.mem_map.mp here
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp atRow
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [names,List.length_map,List.length_drop,Array.length_toList] at inside
  have := decl.count
  obtain ⟨k,call,eq⟩ := absolute (firstNonlocal f) i (by omega)
  refine ⟨_,?_,ms,b,f,archive,atFile,read,eq,?_⟩
  · simp only [symbolIndex,header_read archive atFile read,call,bind_ok]
  · rw [eq]
    exact declared_slot read decl size hit

end LinkReference.Batch

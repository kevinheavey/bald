import IdentBytes

open Aeneas Aeneas.Std Result ident Wasm.Wire alloc.vec
namespace Wasm.Identifier

def sectionName : Bytes := [8#u8,98#u8,117#u8,105#u8,108#u8,100#u8,95#u8,105#u8,100#u8]
def payload (n : Nat) := n + 9 + (leb n).length
def header (n : Nat) := 0#u8 :: (leb (payload n) ++ sectionName ++ leb n)

theorem named : SECTION_NAME.val = sectionName := by
  rw [SECTION_NAME,Array.val_to_slice,Array.make_val]; rfl

theorem nameLen : Slice.len SECTION_NAME = 9#usize := by
  apply UScalar.eq_of_val_eq
  simp [named,sectionName]

def prefixOf (a : Five) (i : Std.Usize) : Result (Slice Std.U8) :=
  core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
    a { «end» := i }

theorem arrayBytes (a : Five) (i : Std.Usize) (bound : i.val ≤ 5) :
    ∃ s, prefixOf a i = ok s ∧ s.val = a.val.take i.val := by
  obtain ⟨s,h,eq,_⟩ := returned
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ a.to_slice (by simpa))
  exact ⟨s,h,by simp [eq,List.slice]⟩

theorem encoded (n : Std.U32) :
    ∃ a i s, uint_bytes n = ok (a,i) ∧ i.val = (leb n.val).length ∧
      prefixOf a i = ok s ∧ s.val = leb n.val := by
  obtain ⟨a,i,read,len,val⟩ := encoding n
  obtain ⟨s,prefixEq,eq⟩ := arrayBytes a i (by rw [len]; exact short32 _)
  exact ⟨a,i,s,read,len,prefixEq,eq.trans val⟩

theorem extend (v : Buffer) (s : Slice Std.U8)
    (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
  returned (Vec.extend_from_slice_spec _ _ _ (by intros; rfl) room)

theorem headerSize (n : Std.U32) (p : Std.U32) (eq : p.val = payload n.val) :
    (header n.val).length ≤ 20 := by
  have h := short32 n
  have h' := short32 p
  simp only [header,List.length_cons,List.length_append,← eq]
  have : sectionName.length = 9 := rfl
  omega

theorem overhead (i : Std.Usize) (bound : i.val ≤ 5) :
    ∃ m, (9#usize + i = ok m ∧ Std.Usize.wrapping_add 9#usize i = m) ∧
      (UScalar.cast .U32 m).val = 9 + i.val := by
  obtain ⟨m,run,eq⟩ := returned (UScalar.add_spec (x := 9#usize) (y := i) (by scalar_tac))
  refine ⟨m,OverflowMode.addSize run,?_⟩
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt] <;> scalar_tac

#print axioms encoded
#print axioms headerSize

end Wasm.Identifier

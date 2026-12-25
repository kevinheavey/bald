import ResolveBindUndefined
import LoopRounds
import LinkReserved
import NameBytes

/-! The names of the image that Bald surely defines itself. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
open NameBytes (bytes)
open LinkReserved (ascii)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A comparison with a literal. -/
theorem literal_eq (n : Slice Std.U8) {k : Std.Usize} (a : Array Std.U8 k) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a = ok (decide (bytes n = a.val.map (·.val))) := by
  have total : ∃ b, core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a = ok b := by
    have e : (Array.to_slice a).val = a.val := by simp
    have key : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a =
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 n (Array.to_slice a) := by
      unfold core.slice.cmp.PartialEqSlice.eq core.array.equality.SliceArray.eq
      simp only [Slice.length,e]
      split
      · congr 1
        funext x
        have : x.1.val = x.2.val ↔ x.1 = x.2 := ⟨UScalar.eq_of_val_eq,fun h => by rw [h]⟩
        simp [this]
      · rfl
    exact ⟨_,key.trans (core.slice.cmp.PartialEqSlice.eq_u8 ..)⟩
  obtain ⟨b,ran⟩ := total
  rw [ran]
  congr 1
  exact Bool.eq_iff_iff.mpr ((NameBytes.literal ran).trans (by simp))

theorem one_of_eq (n : Slice Std.U8) (names : Slice (Slice Std.U8)) :
    bald_elf_reserved_symbols.one_of n names = ok (decide (∃ c ∈ names.val, bytes n = bytes c)) := by
  have go (k i : Nat) (left : names.val.length - i = k) :
      bald_elf_reserved_symbols.one_of_loop ⟨names,i⟩ n = ok (decide (∃ c ∈ names.val.drop i, bytes n = bytes c)) := by
    induction k generalizing i with
    | zero =>
      have past : names.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.last (y := false) (by
        simp [bald_elf_reserved_symbols.one_of_loop.body,LoopRounds.noItem names i past])]
      simp [past]
    | succ k ih =>
      have inside : i < names.val.length := by omega
      obtain ⟨next,_,_⟩ := LoopRounds.item names i _ _ (List.drop_eq_getElem_cons inside)
      by_cases eq : n.val.map UScalar.val = names.val[i].val.map UScalar.val
      · rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.last (y := true) (by
          simp [bald_elf_reserved_symbols.one_of_loop.body,next,core.slice.cmp.PartialEqSlice.eq_u8,eq])]
        congr 1
        exact (decide_eq_true ⟨_,by rw [List.drop_eq_getElem_cons inside]; exact List.mem_cons_self,eq⟩).symm
      · rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.more (y := ⟨names,i+1⟩) (by
          simp [bald_elf_reserved_symbols.one_of_loop.body,next,core.slice.cmp.PartialEqSlice.eq_u8,eq])]
        rw [← bald_elf_reserved_symbols.one_of_loop,ih _ (by omega)]
        have differ : ¬ bytes n = bytes names.val[i] := eq
        congr 1
        rw [List.drop_eq_getElem_cons inside]
        simp only [List.mem_cons,exists_eq_or_imp,differ,false_or]
  simpa [bald_elf_reserved_symbols.one_of,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using go _ 0 rfl

private theorem one_of_any (n : Slice Std.U8) (names : Slice (Slice Std.U8)) :
    bald_elf_reserved_symbols.one_of n names = ok (names.val.any fun c => bytes n == bytes c) := by
  rw [one_of_eq]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp)

/-- The fixed names that GNU ld defines in a static x86-64 program. -/
def gnuImage : List (List Nat) := [
  "__ehdr_start","__executable_start","etext","_etext","__etext","edata","_edata","__bss_start","end","_end",
  "__rela_iplt_start","__rela_iplt_end","__preinit_array_start","__preinit_array_end","__init_array_start",
  "__init_array_end","__fini_array_start","__fini_array_end"].map ascii

private theorem at_ {n : Slice Std.U8} {i : Std.Usize} {v : Nat} (h : (bytes n)[i.val]? = some v) :
    ∃ x : Std.U8, Slice.index_usize n i = ok x ∧ x.val = v := by
  simp only [bytes,List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨x,is,e⟩ := h
  exact ⟨x,by simp [Slice.index_usize,is],e⟩

private theorem maybe {n : Slice Std.U8} (mem : bytes n ∈ gnuImage) :
    bald_elf_reserved_symbols.may_be_linker_defined n = ok true := by
  have shape : ∀ b ∈ gnuImage, 3 ≤ b.length ∧ b.length ≤ 21 ∧
      ((b[0]? = some 95 ∧ ∃ v, b[1]? = some v ∧ v ≠ 90) ∨ b[0]? = some 101) := by
    intro b hb
    have : (3 ≤ b.length ∧ b.length ≤ 21 ∧ ((b[0]? = some 95 ∧ (b[1]?.any (· != 90)) = true) ∨ b[0]? = some 101)) := by
      revert b; decide
    refine ⟨this.1,this.2.1,this.2.2.imp (fun h => ⟨h.1,?_⟩) id⟩
    have two := h.2
    cases e : b[1]? with
    | none => simp [e] at two
    | some v => exact ⟨v,rfl,by simpa [e] using two⟩
  obtain ⟨low,high,first⟩ := shape _ mem
  have len : (bytes n).length = n.val.length := by simp [bytes]
  rw [len] at low high
  have a : ¬ Slice.len n < 3#usize := by simp [UScalar.lt_equiv]; omega
  have b : ¬ Slice.len n > 21#usize := by simp [UScalar.lt_equiv]; omega
  unfold bald_elf_reserved_symbols.may_be_linker_defined
  rcases first with ⟨h0,v,h1,ne⟩ | h0
  · obtain ⟨x,gx,ex⟩ := at_ (i := 0#usize) h0
    obtain ⟨y,gy,ey⟩ := at_ (i := 1#usize) h1
    have : x = 95#u8 := UScalar.eq_of_val_eq ex
    have : y ≠ 90#u8 := fun e => ne (by rw [← ey,e]; rfl)
    subst x
    rw [ite_eq_right a,ite_eq_right b,gx]
    simp [gy,this]
  · obtain ⟨x,gx,ex⟩ := at_ (i := 0#usize) h0
    have : x = 101#u8 := UScalar.eq_of_val_eq ex
    subst this
    simp [a,b,gx]

/-- Bald defines each of them for GNU ld's default script. -/
theorem image_own {p : bald_elf_reserved_symbols.Policy} (arch : p.arch = some .X86_64) (gnu : p.lld = false)
    (standard : p.standard = true) {n : Slice Std.U8} (mem : bytes n ∈ gnuImage) (dynamic : Bool) :
    bald_elf_reserved_symbols.Policy.defines_image p n dynamic false false = ok true := by
  have may := maybe mem
  obtain ⟨lld,std,arch_,tls⟩ := p
  cases arch; cases gnu; cases standard
  simp only [gnuImage,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (simp only [bald_elf_reserved_symbols.Policy.defines_image,bald_elf_reserved_symbols.Policy.defines,may,
      bald_elf_reserved_symbols.is_gnu_bound,bald_elf_reserved_symbols.is_linker_defined,
      bald_elf_reserved_symbols.Policy.is_other_iplt_bound,bald_resolve_types.is_other_iplt_bound,
      bald_elf_reserved_symbols.Policy.on_target,bald_elf_reserved_symbols.Policy.on_linker,one_of_any,literal_eq,h,lift,bind_ok,ite_true]
     simp [bytes,ascii,bald_elf_types.Arch.uses_rela])

#print axioms image_own
end bald_resolve_bind_undefined

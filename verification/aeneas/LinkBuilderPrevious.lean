import LinkBuilderOffsets

/-! Decode the four columns used by Previous at the current section.
The flags also determine whether a row needs a size word, a section
hash, a window hash, both or neither. -/
namespace LinkPatch.Builder.Cache
open Aeneas Aeneas.Std Result PatchCache PatchCache.bald_input_fingerprint

structure Columns where
  flag : Std.U8
  size : Std.U32
  hash : Std.U64
  window : Std.U64

def Columns.previous (c : Columns) : PatchPolicy.Previous :=
  ⟨translate (mode c.flag.val),c.flag,c.size,c.hash,c.window⟩

def columns (p : PatchBlobView) (i : Nat) : Option Columns := do
  let flag ← p.flags.val[i]?
  let size ← p.sizes.val[i]?
  let hash ← p.sechash.val[i]?
  let win ← p.winhash.val[i]?
  return ⟨flag,size,hash,win⟩

noncomputable def previous (p : PatchBlobView) (s : Std.U32) :
    Result (Option PatchPolicy.Previous) := do
  let check ← PatchBlobView.impl.check p s
  ok ((columns p s.val).map fun c => ⟨translate check,c.flag,c.size,c.hash,c.window⟩)

theorem loaded (p : PatchBlobView) (s : Std.U32) :
    previous p s = ok ((columns p s.val).map Columns.previous) := by
  rw [previous,reads,bind_ok]
  cases h : columns p s.val with
  | none => rfl
  | some c =>
    simp only [columns,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨f,hf,_,_,_,_,_,_,rfl⟩ := h
    rw [hf]
    rfl

def sizeWord (flag : Nat) : Bool :=
  match mode flag with
  | .Hashed | .Output => true
  | .Aggregate | .Ignored => false

def recognized (flag : Nat) :=
  flag &&& 56 ∈ [0,8,16,32]

theorem sizeFor (flag : Nat) (valid : recognized flag) :
    sizeWord flag = (flag &&& 56 == 0 || flag &&& 56 == 8) := by
  simp only [recognized,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with h|h|h|h <;> simp [sizeWord,mode,h]

theorem hashFor (flag : Nat) (valid : recognized flag) :
    mode flag = .Hashed ↔ flag &&& 56 = 0 := by
  simp only [recognized,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with h|h|h|h <;> simp [mode,h]

instance (flag : Nat) : Decidable (recognized flag) := by unfold recognized; infer_instance

theorem stored (f : Std.U8) :
    has_size_word f = ok (if recognized f.val then some (sizeWord f.val) else none) := by
  have bits : CHECK_BITS = 56#u8 := by unfold CHECK_BITS; decide
  simp [has_size_word,bits,lift]
  have masked : f.val &&& 56 = (f &&& 56#u8).val := rfl
  generalize f &&& 56#u8 = v at *
  have zero : (0#uscalar : Std.U8).val = 0 := rfl
  have eight : (8#uscalar : Std.U8).val = 8 := rfl
  have sixteen : (16#uscalar : Std.U8).val = 16 := rfl
  have thirtyTwo : (32#uscalar : Std.U8).val = 32 := rfl
  split <;> simp_all [recognized,sizeWord,mode,UScalar.eq_equiv]

theorem accepted {f : Std.U8} {b : Bool} (read : has_size_word f = ok (some b)) :
    recognized f.val ∧ sizeWord f.val = b ∧
    b = (f.val &&& 56 == 0 || f.val &&& 56 == 8) ∧ (mode f.val = .Hashed ↔ f.val &&& 56 = 0) := by
  rw [stored,Result.ok.injEq] at read
  split at read
  · rename_i good
    cases read
    exact ⟨good,rfl,sizeFor _ good,hashFor _ good⟩
  · contradiction

end LinkPatch.Builder.Cache
#print axioms LinkPatch.Builder.Cache.loaded
#print axioms LinkPatch.Builder.Cache.sizeFor
#print axioms LinkPatch.Builder.Cache.hashFor
#print axioms LinkPatch.Builder.Cache.stored
#print axioms LinkPatch.Builder.Cache.accepted

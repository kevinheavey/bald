import CrelCompact
import ParseBytes
import LinkStaticRelocations
import Mathlib.Tactic.IntervalCases

/-! The rows that the parser keeps of a compact relocation table, with addends in the table or in the contents of the section. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open bald_elf_abi (Rela Shdr)
open Stub (field unsigned)
open bald_elf_crel (CrelTable Same Highest full_ok compact_ok)
open bald_reloc_records (CompactRela Relocations)
open bald_input_relocations
open LinkCrel (Record)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem head_of {b : Slice Std.U8} {c : CrelTable} (h : CrelTable.parse b = ok (.Ok c)) : CrelTable.impl.header b = ok (.Ok c) := by
  unfold CrelTable.parse at h
  peel h with r head
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · peel h with i _i
    peel h with i2 _i2
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
    · cases same h; exact head
  · exact (residual h).elim

/-- The header says whether the records have addends. -/
theorem explicit_of {c : CrelTable} {o} (h : CrelTable.explicit c = ok o) : LinkCrel.explicit c.header.val = o.isSome := by
  unfold CrelTable.explicit at h
  peel h with i four
  unfold core.bool.Bool.then_some at h
  have bit : (i != 0#u64) = LinkCrel.explicit c.header.val := by
    unfold LinkCrel.explicit
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,not_iff_not,← same four]
    show _ ↔ (c.header &&& 4#u64).val = 0
    exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq (e.trans rfl)⟩
  rw [← bit]
  split at h <;> cases same h
  · exact ‹(i != 0#u64) = true›
  · exact Bool.eq_false_iff.mpr ‹¬(i != 0#u64) = true›

/-- Reading directly into the compact buffer and retaining a whole table
obey the same row specification. -/
theorem compact_listed {b : Slice Std.U8} {c : CrelTable} {buffer ir out} (parsed : CrelTable.parse b = ok (.Ok c))
    (short : CrelTable.compact c buffer = ok (.Ok (.Complete ir),out)) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit c.header.val ∧ Highest t.rows ir.maximum.val ∧
      ∃ l, List.Forall₂ (fun c x => CompactRela.decode c = ok x) ir.rows.val l ∧ List.Forall₂ Same l t.rows := by
  obtain ⟨t,ref,explicit_,top,rows_⟩ := compact_ok (head_of parsed) short
  obtain ⟨l,left,right⟩ : ∃ l, List.Forall₂ (fun c x => CompactRela.decode c = ok x) ir.rows.val l ∧ List.Forall₂ Same l t.rows := by
    clear ref explicit_ top
    generalize ir.rows.val = cs at rows_
    generalize t.rows = rs at rows_
    induction rows_ with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons one _ ih =>
      obtain ⟨x,a,b⟩ := one
      obtain ⟨l,ls,rs⟩ := ih
      exact ⟨x::l,.cons a ls,.cons b rs⟩
  exact ⟨t,ref,explicit_,top,l,left,right⟩

omit [Calls σ] in
/-- The parser keeps the rows that the reference decodes, and their largest symbol. -/
theorem retained_ok {b : Slice Std.U8} {c : CrelTable} {storage rows m} (parsed : CrelTable.parse b = ok (.Ok c))
    (h : bald_input_relocation_rows.retained (σ := σ) storage c = ok (.Ok (rows,m))) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit c.header.val ∧ Highest t.rows m.1.val ∧
      ∃ l, (match rows with | .Full s => l = s.val | .Compact s => List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l) ∧ List.Forall₂ Same l t.rows := by
  have head := head_of parsed
  unfold bald_input_relocation_rows.retained at h
  peel h with room _r
  peel h with r short
  obtain ⟨r,o⟩ := r
  dsimp only [Std.uncurry] at h
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual h).elim
  cases v with
  | Complete ir =>
    cases same h
    exact compact_listed parsed short
  | NeedsFull =>
    dsimp only at h
    peel h with room _r
    peel h with r full
    obtain ⟨r,o⟩ := r
    dsimp only [Std.uncurry] at h
    peel h with cf go
    obtain ⟨ir,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual h).elim
    cases same h
    obtain ⟨t,ref,explicit_,top,_,rows_⟩ := full_ok head full
    exact ⟨t,ref,explicit_,top,_,rfl,rows_⟩

/-- The same for all rows in their full form. -/
theorem decode_ok {b : Slice Std.U8} {c : CrelTable} {xs} (parsed : CrelTable.parse b = ok (.Ok c)) (h : CrelTable.decode c = ok (.Ok xs)) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit c.header.val ∧ List.Forall₂ Same xs.val t.rows := by
  have head := head_of parsed
  unfold CrelTable.decode at h
  peel h with n _n
  peel h with room _r
  peel h with p open_
  cases same open_
  peel h with r full
  obtain ⟨r,o⟩ := r
  dsimp only [Std.uncurry] at h
  peel h with cf go
  obtain ⟨ir,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual h).elim
  peel h with v made
  cases same h
  obtain ⟨t,ref,explicit_,_,slots,rows_⟩ := full_ok head full
  refine ⟨t,ref,explicit_,?_⟩
  unfold bald_elf_crel.initialized_rows at made
  obtain ⟨_,made⟩ | ⟨_,made⟩ := tested made
  · rw [← same made]
    simp only [alloc.vec.Vec.val,Slice.from_val]
    rw [slots]
    simpa using rows_
  · exact (failed made).elim

/-! ## Addends in the contents -/

theorem width_low {k n : Nat} (ref : LinkReference.StaticRelocations.width k = .ok n) : k ≤ 50 := by
  by_contra high
  unfold LinkReference.StaticRelocations.width LinkObjects.gotKind LinkObjects.kindOf at ref
  split at ref
  · rename_i h; simp at h; omega
  split at ref
  · rename_i h; simp at h; omega
  split at ref
  · rename_i h; simp at h; omega
  split at ref
  · rename_i h; split at h <;> first | omega | cases h
  · split at ref <;> first | omega | cases ref

/-- Bald and the reference agree on the width of the field, and the reference knows no type whose addend lies behind another word. -/
theorem field_ok {kind : Std.U32} {w s n} (h : bald_reloc_wire.implicit.field 62#u16 kind = ok (.Ok (w,s)))
    (ref : LinkReference.StaticRelocations.width kind.val = .ok n) : w.val = n ∧ s.val = 0 := by
  have low := width_low ref
  generalize at_ : kind.val = k at ref low
  have is : kind = ⟨BitVec.ofNat 32 k⟩ := UScalar.eq_of_val_eq (by rw [at_]; simp [UScalar.val]; omega)
  subst is
  interval_cases k <;> first | (cases ref; done) | (cases ref; cases same h; exact ⟨rfl,rfl⟩)

/-- A field has at most eight bytes. -/
theorem field_sizes {k n : Nat} (ref : LinkReference.StaticRelocations.width k = .ok n) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  have form (f : LinkLayout.Form) : f.width = 1 ∨ f.width = 2 ∨ f.width = 4 ∨ f.width = 8 := by cases f <;> decide
  unfold LinkReference.StaticRelocations.width at ref
  split at ref
  · cases ref; decide
  split at ref
  · cases ref; decide
  split at ref
  · cases ref; decide
  split at ref
  · rename_i kind _
    cases ref; exact .inr (form _)
  · cases kind : LinkObjects.kindOf k with
    | error e => rw [kind] at ref; cases ref
    | ok v => rw [kind] at ref; cases ref; exact .inr (form _)

/-- Shifting a number up and back copies its sign. -/
theorem sign_back (y : BitVec 64) {n : Nat} (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (small : y.toNat < 2^(8*n)) :
    ((y <<< (64-8*n)).sshiftRight (64-8*n)).toNat = if y.toNat < 2^(8*n-1) then y.toNat else 2^64 - 2^(8*n) + y.toNat := by
  have back (z : BitVec 64) : z.toInt = if 2*z.toNat < 2^64 then (z.toNat : Int) else (z.toNat : Int) - 2^64 := BitVec.toInt_eq_toNat_cond z
  have one := BitVec.toInt_sshiftRight (x := y <<< (64-8*n)) (n := 64-8*n)
  rw [back,back,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Int.shiftRight_eq_div_pow] at one
  generalize (y <<< (64-8*n)).sshiftRight (64-8*n) = z at one ⊢
  have top := z.isLt
  generalize z.toNat = w at *
  generalize y.toNat = v at *
  rcases size with rfl | rfl | rfl | rfl <;> norm_num at one small top ⊢ <;> split at one <;> split at one <;> (try split) <;> omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A field with fewer than eight bytes, read as a number with a sign. -/
theorem signed_ok {x : Std.U64} {b : Std.U32} {v : Std.I64} {n : Nat} (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (is : b.val = 8*n) (small : x.val < 2^(8*n))
    (h : bald_reloc_wire.implicit.signed x b = ok v) : v.bv.toNat = if x.val < 2^(8*n-1) then x.val else 2^64 - 2^(8*n) + x.val := by
  unfold bald_reloc_wire.implicit.signed at h
  peel h with i less
  peel h with i1 up
  peel h with i2 cast_
  cases same cast_
  have by_ : i.val = 64-8*n := by
    rw [bald_elf_crel.minus (a := 64#u32) (by rw [is]; show 8*n ≤ 64; omega) (by first | exact .inl less | exact .inr less),is]; rfl
  have up : i1.bv = x.bv <<< (64-8*n) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,← by_]
    exact bald_elf_crel.raised (by omega) (by first | exact .inl up | exact .inr up)
  have down : v.bv = (i1.bv.setWidth 64).sshiftRight (64-8*n) := by
    rw [← by_]
    first
      | (change IScalar.shiftRight _ i.val = ok v at h
         unfold IScalar.shiftRight at h
         obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
         · rw [← same h]; rfl
         · exact (failed h).elim)
      | (peel h with i3 again
         cases same (again.symm.trans less)
         rw [← same h]
         show BitVec.sshiftRight _ (i.val % 64) = _
         rw [Nat.mod_eq_of_lt (by omega)]
         rfl)
  rw [down,up]
  simpa using sign_back x.bv size small

theorem unsigned_small : ∀ l : List Std.U8, unsigned l < 2^(8*l.length)
  | [] => by simp [unsigned]
  | b :: l => by
    have := unsigned_small l
    have := b.hBounds
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,unsigned]
    simp at this
    omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem addend_ok {kind : Std.U32} {f : Slice Std.U8} {v : Std.I64} (size : f.val.length = 1 ∨ f.val.length = 2 ∨ f.val.length = 4 ∨ f.val.length = 8)
    (h : bald_reloc_wire.implicit.addend 62#u16 kind f false = ok v) :
    v.bv.toNat = if unsigned f.val < 2^(8*f.val.length-1) then unsigned f.val else 2^64 - 2^(8*f.val.length) + unsigned f.val := by
  unfold bald_reloc_wire.implicit.addend at h
  dsimp only at h
  peel h with p open_
  obtain ⟨s,back⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with s1 copy
  have from_ : (back s1).val = f.val ++ List.replicate (8-f.val.length) 0#u8 := by
    simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at open_
    peel open_ with q cut
    obtain ⟨_,cut⟩ | ⟨_,cut⟩ := tested cut
    case inr => exact (failed cut).elim
    cases same cut
    cases same open_
    have same_ : s1 = f := by
      unfold core.slice.Slice.copy_from_slice at copy
      obtain ⟨_,copy⟩ | ⟨_,copy⟩ := tested copy
      · exact (same copy).symm
      · exact (failed copy).elim
    subst same_
    dsimp only
    rw [Array.from_slice_val _ _ (by simp)]
    simp only [Slice.from_val,Array.to_slice,Array.repeat]
    have few : s1.val.length ≤ 8 := by omega
    simp only [List.setSlice!,List.take_zero,List.nil_append]
    rcases size with n | n | n | n <;> simp [n]
  simp only [show ¬(62#u16 : Std.U16) = 183#u16 by decide,show ¬(62#u16 : Std.U16) = 22#u16 by decide,ite_false,Bool.false_eq_true] at h
  peel h with q open2
  cases same open2
  dsimp only [Std.uncurry] at h
  peel h with raw made
  cases same made
  peel h with i2 cast_
  peel h with i3 times_
  peel h with w signs
  cases same h
  have value : (core.num.U64.from_le_bytes (back s1)).val = unsigned f.val := by
    rw [Stub.word64,from_]
    have pad : ∀ (l : List Std.U8) (n : Nat), unsigned (l ++ List.replicate n 0#u8) = unsigned l := by
      intro l n
      induction l with
      | nil => induction n with
        | zero => rfl
        | succ n ih => rw [List.replicate_succ]; simpa [unsigned] using ih
      | cons b l ih => simp [unsigned,ih]
    exact pad _ _
  have width_ : i3.val = 8*f.val.length := by
    have len : f.len.val = f.val.length := rfl
    have wide : i2.val = f.val.length := by
      rw [← same cast_,UScalar.cast_val_eq,len]
      exact Nat.mod_eq_of_lt (by simp; omega)
    have : i3.val = i2.val * 8 := by
      first
        | exact times times_
        | (rw [← same times_,Std.U32.wrapping_mul_val_eq]
           exact Nat.mod_eq_of_lt (by rw [wide]; simp [UScalar.size_def]; omega))
    omega
  have small : unsigned f.val < 2^(8*f.val.length) := unsigned_small _
  rw [← value] at small ⊢
  exact signed_ok size width_ small signs

#print axioms retained_ok
#print axioms addend_ok
#print axioms decode_ok

end bald_input_parse

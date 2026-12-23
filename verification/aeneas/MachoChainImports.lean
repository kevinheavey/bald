import MachoOctets
import MachoChainEncoding
import MachoLinkTablesChainProofs

/-! Bald's import records are the reference's, and the table's format is the
narrowest one that holds them. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_chain_encoding bald_macho_chain_encoding.imports
open MachoLink (Origin)
open MachoLink.Tables (le record fits fits_cons fits_nil twos signedFits)
open MachoLink.Tables.Chain (Import importFields ordinal)
open MachoOctets
namespace MachoChainImports
set_option linter.unusedSimpArgs false

/-- The numbers that dyld gives to libraries. -/
def dylib : Origin → Int
  | .self => 0
  | .main => -1
  | .flat => -2
  | .weak => -3
  | .library i => i + 1

def kind : ImportFormat → Nat
  | .Plain => 1
  | .Addend => 2
  | .Wide => 3

/-- `row` says what `i` says. -/
structure Says (row : ImportRow) (i : Import) : Prop where
  origin : row.ordinal.val = dylib i.origin
  weak : row.weak = i.optional
  addend : row.addend.val = i.addend

theorem bits (d : Std.I64) : d.bv.toNat = twos 64 d.val := by
  have v : d.val = d.bv.toInt := rfl
  have := d.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at v
  simp only [twos]
  split_ifs at * <;> omega

/-- The low bits of a library's number, for an ordinal that the reference allows. -/
private theorem low {n : Nat} (hn : n = 8 ∨ n = 16) {o : Origin} {v : Nat} (h : ordinal n o = .ok v) (d : Std.I64)
    (is : d.val = dylib o) : d.bv.toNat % 2 ^ n = v ∧ v < 2 ^ n := by
  rw [bits]
  rcases hn with rfl | rfl <;> cases o <;>
    simp only [ordinal,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq,
      Except.ok.injEq] at h <;>
    simp only [dylib] at is <;> simp only [twos]
  all_goals first
    | (subst h; split_ifs <;> omega)
    | (obtain ⟨_,_,rfl⟩ := h; split_ifs <;> omega)

private theorem flag32 (b : Bool) : (core.convert.num.FromU32Bool.from b).bv.toNat = b.toNat := by cases b <;> rfl
private theorem flag64 (b : Bool) : (core.convert.num.FromU64Bool.from b).bv.toNat = b.toNat := by cases b <;> rfl
private theorem bool (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem narrow (o : BitVec 64) (b : Bool) (n : BitVec 32) (small : n.toNat < 2 ^ 23) :
    ((o &&& 255#64).setWidth 32 ||| (core.convert.num.FromU32Bool.from b).bv <<< 8 ||| n <<< 9).toNat =
      MachoLink.Tables.pack [(8,o.toNat % 2 ^ 8),(1,b.toNat),(23,n.toNat)] := by
  have one := flag32 b
  have := bool b
  have a : ((o &&& 255#64).setWidth 32).toNat = o.toNat % 2 ^ 8 := by
    rw [BitVec.toNat_setWidth,OrFields.mask _ _ 8 (by decide)]; omega
  rw [OrFields.three _ _ _ 8 9 (by omega) (by omega) (by decide) (by omega),a,one]
  simp only [MachoLink.Tables.pack,Nat.reducePow]; omega

private theorem broad (o : BitVec 64) (b : Bool) (n : BitVec 32) :
    (o &&& 65535#64 ||| (core.convert.num.FromU64Bool.from b).bv <<< 16 ||| n.setWidth 64 <<< 32).toNat =
      MachoLink.Tables.pack [(16,o.toNat % 2 ^ 16),(1,b.toNat),(15,0),(32,n.toNat)] := by
  have one := flag64 b
  have := bool b
  have := n.isLt
  have a : (o &&& 65535#64).toNat = o.toNat % 2 ^ 16 := OrFields.mask _ _ 16 (by decide)
  have c : (n.setWidth 64).toNat = n.toNat := by rw [BitVec.toNat_setWidth]; omega
  rw [OrFields.three _ _ _ 16 32 (by omega) (by omega) (by decide) (by omega),a,one,c]
  simp only [MachoLink.Tables.pack,Nat.reducePow]; omega

/-- A field that fits its bytes becomes those bytes. -/
private theorem cons {n v : Nat} {r : List (Nat × Nat)} {m : List UInt8} (fit : v < 256 ^ n) (rest : record r = .ok m) :
    record ((n,v) :: r) = .ok (le n v ++ m) := by
  simp only [record,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq]
  exact ⟨(),fit,m,rest,rfl⟩

private theorem near (n : Nat) {x : Int} (h : signedFits (n+1) x = true) : twos (n+1) x < 2 ^ (n+1) :=
  (MachoLink.Tables.untwos_twos n h).2

/-- The low half of an addend that fits it. -/
private theorem half (d : Std.I64) (h : signedFits 32 d.val = true) : (d.bv.setWidth 32).toNat = twos 32 d.val := by
  have less := near 31 h
  rw [BitVec.toNat_setWidth,bits]
  simp only [signedFits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [twos] at less ⊢
  split_ifs at less ⊢ <;> omega

/- These compare only the numbers, not the code that makes bytes of them. -/
private theorem via32 {out r : alloc.vec.Vec Std.U8} {a b : Std.U32} (same : a = b)
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U32.to_le_bytes b)) = ok r) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U32.to_le_bytes a)) = ok r := same ▸ run
private theorem via64 {out r : alloc.vec.Vec Std.U8} {a b : Std.U64} (same : a = b)
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U64.to_le_bytes b)) = ok r) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U64.to_le_bytes a)) = ok r := same ▸ run

/-- The bytes that `put_import` appends are the reference's record. -/
theorem put (out : alloc.vec.Vec Std.U8) (f : ImportFormat) (row : ImportRow) (i : Import) (same : Says row i)
    {l : List (Nat × Nat)} (fields : importFields (kind f) row.name_offset.val i = .ok l)
    (room : out.val.length + MachoLink.Tables.Chain.importSize (kind f) ≤ Std.Usize.max) :
    ∃ r m, put_import out f row = ok r ∧ record l = .ok m ∧ octets r.val = octets out.val ++ m := by
  obtain ⟨origin,weak,addend⟩ := same
  have some_ : row.name_offset.bv.toNat = row.name_offset.val := rfl
  cases f with
  | Plain =>
    simp only [kind,MachoLink.Tables.Chain.importSize] at room
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,none_⟩,rfl⟩ := fields
    have num := (low (.inl rfl) ho row.ordinal origin).1
    have word := narrow row.ordinal.bv row.weak row.name_offset.bv sn
    rw [num,weak,some_] at word
    obtain ⟨r,run,e,_⟩ := push32 out ⟨(row.ordinal.bv &&& 255#64).setWidth 32 |||
      (core.convert.num.FromU32Bool.from row.weak).bv <<< 8 ||| row.name_offset.bv <<< 9⟩ (by omega)
    refine ⟨r,_,?_,cons ?_ rfl,?_⟩
    · straight [put_import,core.num.I64.cast_unsigned]
      refine via32 ?_ run
      rfl
    · rw [← word]; exact BitVec.isLt _
    · rw [e,List.append_nil,← word,weak]; rfl
  | Addend =>
    simp only [kind,MachoLink.Tables.Chain.importSize] at room
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,far⟩,rfl⟩ := fields
    have num := (low (.inl rfl) ho row.ordinal origin).1
    have word := narrow row.ordinal.bv row.weak row.name_offset.bv sn
    rw [num,weak,some_] at word
    rw [← addend] at far ⊢
    obtain ⟨r,run,e,len⟩ := push32 out ⟨(row.ordinal.bv &&& 255#64).setWidth 32 |||
      (core.convert.num.FromU32Bool.from row.weak).bv <<< 8 ||| row.name_offset.bv <<< 9⟩ (by omega)
    obtain ⟨t,run',e',_⟩ := push32 r ⟨row.addend.bv.setWidth 32⟩ (by omega)
    refine ⟨t,_,?_,cons ?_ (cons (near 31 far) rfl),?_⟩
    · straight [put_import,core.num.I64.cast_unsigned]
      refine (Straight.pass (via32 ?_ run) _).trans (via32 ?_ run') <;> rfl
    · rw [← word]; exact BitVec.isLt _
    · rw [e',e,List.append_nil,← word,weak,← half _ far,List.append_assoc]; rfl
  | Wide =>
    simp only [kind,MachoLink.Tables.Chain.importSize] at room
    simp only [kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
      decide_eq_true_eq,fits_cons,fits_nil,and_true] at fields
    obtain ⟨o,ho,_,⟨⟨so,sw,sn⟩,far⟩,rfl⟩ := fields
    have num := (low (.inr rfl) ho row.ordinal origin).1
    have word := broad row.ordinal.bv row.weak row.name_offset.bv
    rw [num,weak,some_] at word
    rw [← addend] at far ⊢
    obtain ⟨r,run,e,len⟩ := push64 out ⟨row.ordinal.bv &&& 65535#64 |||
      (core.convert.num.FromU64Bool.from row.weak).bv <<< 16 ||| row.name_offset.bv.setWidth 64 <<< 32⟩ (by omega)
    obtain ⟨t,run',e',_⟩ := push64 r ⟨row.addend.bv⟩ (by omega)
    refine ⟨t,_,?_,cons ?_ (cons (near 63 far) rfl),?_⟩
    · straight [put_import,core.num.I64.cast_unsigned]
      refine (Straight.pass (via64 ?_ run) _).trans (via64 ?_ run') <;> rfl
    · rw [← word]; exact BitVec.isLt _
    · rw [e',e,List.append_nil,← word,weak,← bits,List.append_assoc]; rfl

#print axioms put

end MachoChainImports

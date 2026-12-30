import MachoNamesMeasured

/-! A string table with `_f` in two places. One symbol has each of them, and a third has no name. -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
open bald_macho_types (Nlist64)
namespace MachoNamesMeasuredExample
open MachoNamesMeasured

/-- A name's bytes added up. -/
instance : Foreign Unit where
  function0 s := ok ⟨BitVec.ofNat 64 (s.val.map (·.val)).sum⟩

/-- NUL, `_f`, NUL, `_f` and NUL. -/
def strings : Slice Std.U8 := .from [0#u8,95#u8,102#u8,0#u8,95#u8,102#u8,0#u8] (by scalar_tac)

def symbol (offset : Std.U32) : Nlist64 := { n_strx := offset, n_type := 15#u8, n_sect := 1#u8, n_desc := 0#u16, n_value := 0#u64 }

def symbols : Slice Nlist64 := .from [symbol 4#u32,symbol 0#u32,symbol 1#u32] (by scalar_tac)

theorem symbols_val : symbols.val = [symbol 4#u32,symbol 0#u32,symbol 1#u32] := Slice.from_val _ _
theorem strings_val : strings.val = [0#u8,95#u8,102#u8,0#u8,95#u8,102#u8,0#u8] := Slice.from_val _ _

/-- Both have the same hash and two bytes. -/
theorem kept : ∃ names h, measure_names strings symbols = ok names ∧ names.lens.val.map (·.val) = [2,0,2] ∧ names.starts.val = [95#u8,0#u8,95#u8] ∧ names.hashes.val[0]? = some h ∧ names.hashes.val[2]? = some h := by
  obtain ⟨names,run,n1,n2,n3,all⟩ := measured (strings := strings) (symbols := symbols) ⟨by rw [symbols_val,strings_val]; decide,by rw [strings_val]; decide,by rw [symbols_val]; simp; scalar_tac⟩ (fun _ => ⟨_,rfl⟩)
  rw [symbols_val] at n1 n2 all
  obtain ⟨l0,f0,h0,a0,b0,c0,k0⟩ := all 0 _ rfl
  obtain ⟨l1,f1,h1,a1,b1,c1,k1⟩ := all 1 _ rfl
  obtain ⟨l2,f2,h2,a2,b2,c2,k2⟩ := all 2 _ rfl
  rw [strings_val] at k0 k1 k2
  have three {α : Type} {l : List α} {a b c : α} (n : l.length = 3) (x : l[0]? = some a) (y : l[1]? = some b) (z : l[2]? = some c) : l = [a,b,c] := by
    match l, n with
    | [_,_,_], _ => cases x; cases y; cases z; rfl
  refine ⟨names,h0,run,?_,?_,c0,?_⟩
  · rw [three n1 a0 a1 a2]; simp only [List.map_cons,List.map_nil,k0.length,k1.length,k2.length]; decide
  · rw [three n2 b0 b1 b2,k0.first,k1.first,k2.first]; decide
  · obtain ⟨s,sv,hs⟩ := k0.hash
    obtain ⟨t,tv,ht⟩ := k2.hash
    have same : s.val = t.val := sv.trans ((by decide : text _ _ = text _ _).trans tv.symm)
    have : s = t := Slice.ext _ _ same
    rw [this,ht] at hs
    rw [c2,Result.ok_injective hs]

#print axioms kept
end MachoNamesMeasuredExample

import MachoReadCommands
import MachoReadNames

/-! The symbol table, as the Lean linker reads it. -/
open Aeneas Aeneas.Std Result bald_macho_atoms LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (Nlist64)
namespace MachoInput
set_option linter.unusedSimpArgs false

/-- One row after another, from row `i` on. -/
def Rowed (d : List Std.U8) (start n i : Nat) (t t' : List Nlist64) : Prop :=
  ∃ more, t' = t ++ more ∧ more.length = n-i ∧ ∀ (k : Nat) (y : Nlist64), more[k]? = some y → RowOf (field d (start+16*(i+k)) 16) y

/-- A name of the string table. Position zero is the empty name. -/
def textAt (strings : List Std.U8) (p : Nat) : String := if p = 0 then "" else named (strings.drop p)

def rowOf (strings : List Std.U8) (y : Nlist64) : MachoLink.Read.Row where
  «name» := textAt strings y.n_strx.val
  type := y.n_type.val
  sect := y.n_sect.val
  desc := y.n_desc.val
  value := y.n_value.val
  other := if y.n_type.val &&& 0xee = 0xa then some (textAt strings y.n_value.val) else none

theorem text_same {l : List Std.U8} {p : Nat} {x} (h : MachoLink.Read.tableName (bytes l) p = .ok x) : x = textAt l p := by
  unfold MachoLink.Read.tableName at h
  unfold textAt
  by_cases z : p = 0
  · simp only [z,beq_self_eq_true,ite_true] at h ⊢; cases h; rfl
  · rw [ite_eq_right (by simpa using z)] at h
    rw [ite_eq_right z]
    unfold MachoLink.Read.name at h
    obtain ⟨_,test,h⟩ := CoreLink.bind_ok.mp h
    have test := CoreLink.require_ok.mp test
    cases h
    rw [Nat.min_self] at test ⊢
    have inside : p ≤ l.length := by
      by_contra c
      rw [CoreLink.findZero,ite_eq_right (by simp; omega)] at test
      simp at test
    have := cut_name l p (l.length-p) (by omega)
    rw [show p+(l.length-p) = (bytes l).size by simp; omega] at this
    rw [this,named]
    congr 3
    simp [field]

theorem rows_same {d : List Std.U8} {start n p size : Nat} {ys : List Nlist64} (rowed : Rowed d start n 0 [] ys) {rows}
    (lean : (Array.range ((bytes (field d start (16*n))).size/16)).mapM (fun i => MachoLink.Read.readRow (bytes (field d start (16*n))) (bytes (field d p size)) (16*i)) = .ok rows)
    (room : start + 16*n ≤ d.length) : rows.toList = ys.map (rowOf (field d p size)) := by
  obtain ⟨_,rfl,long,row⟩ := rowed
  obtain ⟨len,each⟩ := MachoLink.Bald.array_mapM_ok lean
  have width : (bytes (field d start (16*n))).size/16 = n := by rw [bytes_size,field_length room]; omega
  rw [width] at len each
  have len : rows.size = n := by simpa using len
  apply List.ext_getElem?
  intro k
  cases e : ys[k]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp e
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
  | some y =>
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have lt : k < n := by omega
    obtain ⟨r,there,run⟩ := each k k (by simp [lt])
    have is := row k y e
    obtain ⟨type,h1,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨value,h2,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨other,h3,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨at_,h4,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨text,h5,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨sect,h6,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨desc,h7,run⟩ := CoreLink.bind_ok.mp run
    cases run
    unfold MachoLink.Read.otherName at h3
    have part (a w : Nat) (fits : a+w ≤ 16) : num (field d start (16*n)) (16*k+a) w = num (field d (start+16*(0+k)) 16) a w := by
      rw [num_part _ _ _ _ _ (by omega),num_part _ _ _ _ _ fits,show start+(16*k+a) = start+16*(0+k)+a by omega]
    have h1 := (field_num h1).trans ((part 4 1 (by decide)).trans is.n_type.symm)
    have h2 := (field_num h2).trans ((part 8 8 (by decide)).trans is.n_value.symm)
    have h4 := (field_num h4).trans ((part 0 4 (by decide)).trans is.n_strx.symm)
    have h6 := (field_num h6).trans ((part 5 1 (by decide)).trans is.n_sect.symm)
    have h7 := (field_num h7).trans ((part 6 2 (by decide)).trans is.n_desc.symm)
    subst h1 h2 h4 h6 h7
    have h5 := text_same h5
    subst h5
    rw [Array.getElem?_toList,there,List.getElem?_map,e,Option.map_some]
    split at h3
    · rename_i alias_
      obtain ⟨t,h8,h3⟩ := CoreLink.bind_ok.mp h3
      cases h3
      rw [text_same h8,rowOf,ite_eq_left (by simpa using alias_)]
    · rename_i alias_
      cases h3
      rw [rowOf,ite_eq_right (by simpa using alias_)]

end MachoInput

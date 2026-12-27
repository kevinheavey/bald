import DriverProductionRefusalRun

/-! Binding is separate. Only the two file-global rows, separation of g
from the two defined names, and a valid global index are used here. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std bald_undefined_diagnose
open bald_input_types (ObjectFile GlobalId)
open bald_elf_abi (Sym)
open DriverDiagLive DriverProductionRefusal
variable {σ : Type} [Foreign σ]
variable {j : Job σ} {id : GlobalId} {o : ObjectFile (σ := σ)} {s : Sym}

structure Numbers (j : Job σ) (id : GlobalId) : Prop where
  shape : ∃ entry provider, entry ≠ id ∧ provider ≠ id ∧
    j.res.file_globals.val.map (fun r => r.val) = [[entry,id],[provider]]
  range : (show Std.U32 from id).val < j.res.globals.val.length

private theorem uniqueSlot {entry provider : GlobalId} (left : entry ≠ id) (right : provider ≠ id)
    (f k : Nat) (hit : ([[entry,id],[provider]][f]?.bind (·[k]?)) = some id) :
    f = 0 ∧ k = 1 := by
  match f,k with
  | 0,0 => simp [left] at hit
  | 0,1 => exact ⟨rfl,rfl⟩
  | 0,k+2 => simp at hit
  | 1,0 => simp [right] at hit
  | 1,k+1 => simp at hit
  | f+2,_ => simp at hit

theorem reference (nums : Numbers j id) (file : j.args.files.val[0]? = some o)
    (first : o.first_global.val = 1) (symbol : o.symbols.val[2]? = some s)
    (strong : s.st_info = 16#u8) (undef : s.st_shndx = 0#u16) :
    ∃ ref : Reference j.res j.args id, ref.source.file = 0 ∧
      ref.source.index = 2#u32 ∧ ref.source.obj = o ∧ ref.sym = s := by
  obtain ⟨entry,provider,left,right,shape⟩ := nums.shape
  have row : j.res.file_globals.val[0]?.map (fun r => r.val) = some [entry,id] := by
    rw [← List.getElem?_map,shape]; rfl
  obtain ⟨r,atRow,vals⟩ := Option.map_eq_some_iff.mp row
  have ext : o.first_global.val ≤ (2#u32 : Std.U32).val := by rw [first]; decide
  have maps : r.val[(2#u32 : Std.U32).val - o.first_global.val]? = some id := by
    rw [vals,first]; rfl
  have missing : ∀ x, Occurs j.res j.args id x → x.st_shndx = 0#u16 := by
    intro x occ
    have here := occ.maps
    have atSlot := uniqueSlot left right occ.file (occ.index.val - occ.obj.first_global.val)
      (by rw [← shape,List.getElem?_map,occ.atRow]; exact here)
    have obj : occ.obj = o := Option.some.inj
      (occ.atFile.symm.trans (by rw [atSlot.1];exact file))
    have ix : occ.index.val = 2 := by
      have eq := atSlot.2
      rw [obj,first] at eq
      omega
    have atSym := occ.atSymbol
    rw [obj,ix,symbol] at atSym
    exact (Option.some.inj atSym) ▸ undef
  exact ⟨⟨s,⟨0,o,file,2#u32,symbol,ext,r,atRow,maps⟩,strong,missing,nums.range⟩,rfl,rfl,rfl,rfl⟩

#print axioms reference
end LinkReference.Equivalence.DriverRefusalRows

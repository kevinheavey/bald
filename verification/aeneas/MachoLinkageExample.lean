import MachoLinkage

/-! The symbols of an object with a local `_l`, an undefined `_puts`, a function `_f` and `_g`, which stands for `_f`. It has a row for debuggers, too. -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
open bald_macho_types (Nlist64)
open MachoLink (Symbol ObjectFile Candidate)
open MachoLink.Read (Row readSymbol)
namespace MachoLinkageExample
open MachoLinkage

def rows : List Row := [⟨"_l",0xe,1,0,0,none⟩,⟨"main.c",0x64,0,0,0,none⟩,⟨"_puts",1,0,0,0,none⟩,⟨"_f",0xf,1,0,8,none⟩,⟨"_g",0xb,0,0,3,some "_f"⟩]

def text : MachoLink.Section := { (default : MachoLink.Section) with size := 16 }

def symbol (r : Row) : Symbol := match readSymbol r #[text] with | .ok s => s | .error _ => default

/-- Bald has the names by their offsets. -/
def row (type sect : Std.U8) (value : Std.U64) : Nlist64 := { n_strx := 1#u32, n_type := type, n_sect := sect, n_desc := 0#u16, n_value := value }

def ours : List Nlist64 := [row 14#u8 1#u8 0#u64,row 100#u8 0#u8 0#u64,row 1#u8 0#u8 0#u64,row 15#u8 1#u8 8#u64,row 11#u8 0#u8 3#u64]

def called (i : Nat) : String := (rows[i]?).elim "" (·.name)
def stands (i : Nat) : String := ((rows[i]?).bind (·.other)).getD ""

def names : linkage.Names (List String × List String) Unit where
  define w i _ := ok (w.1 ++ [called i.val],w.2)
  want w i _ := ok (w.1,w.2 ++ [called i.val])
  want_target w i _ := ok (.Ok (),(w.1,w.2 ++ [stands i.val]))

theorem takes : Takes names id called stands where
  define _ _ _ := ⟨_,rfl,rfl⟩
  want _ _ _ := ⟨_,rfl,rfl⟩
  want_target _ _ _ := ⟨_,rfl,rfl⟩

def object : ObjectFile := { (default : ObjectFile) with symbols := ((rows.filter (!·.stab)).map symbol).toArray }

def file : Slice (core.result.Result Nlist64 Unit) := Slice.from (ours.map .Ok) (by simp [ours]; scalar_tac)

/-- `_puts` and `_f` are wanted, and `_f` and `_g` defined. -/
theorem searched : ∃ w, linkage.search (core.iter.traits.iterator.IteratorSliceIter (core.result.Result Nlist64 Unit)) names ⟨file,0⟩ ([],[]) = ok (.Ok (),w) ∧ w = (["_f","_g"],["_puts","_f"]) := by
  have read := IteratorStream.slice file
  rw [file,Slice.from_val] at read
  obtain ⟨w,run,is⟩ := file_is takes (f := id) (sections := #[text]) (ys := ours) (rs := rows.map fun r => (r,symbol r)) (by simp [ours,rows]) (fun i y r s hy hr => by
      have lt : i < 5 := by simpa [ours] using (List.getElem?_eq_some_iff.mp hy).1
      interval_cases i <;> (simp only [ours,rows,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq] at hy hr; obtain ⟨rfl,rfl⟩ := hr; subst hy) <;>
        exact ⟨⟨by simp [row],by simp [row],by simp [row,Row.kind]⟩,by first | exact fun _ => rfl | exact fun h => by simp [Row.stab] at h,rfl,by simp [Row.kind,stands,rows],by simp [Row.kind,Row.external]⟩)
    (o := object) (by simp only [object]; rfl) (by simp [ours]; scalar_tac) read rfl (path := "main.o") (always := true) (position := 0)
  exact ⟨w,run,is.trans (by decide)⟩

#print axioms searched
end MachoLinkageExample

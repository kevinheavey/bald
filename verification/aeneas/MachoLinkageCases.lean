import MachoObjectChecks

/-! What single symbols mean to the search of archives. -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
namespace MachoLinkageCases

/-- 0 to 3: its own, defined, defined by another name, and undefined. -/
def of (type sect : Std.U8) (value : Std.U64) : Option Nat :=
  match (linkage.linkage { n_strx := 1#u32, n_type := type, n_sect := sect, n_desc := 0#u16, n_value := value }).match with
  | .ok .Own => some 0
  | .ok .Defined => some 1
  | .ok .Indirect => some 2
  | .ok .Undefined => some 3
  | _ => none

/-- External, and undefined. -/
def Wanted := of 1#u8 0#u8 0#u64
/-- Tentative storage of eight bytes. -/
def Tentative := of 1#u8 0#u8 8#u64
/-- It stands for the name at 9. -/
def Standing := of 11#u8 0#u8 9#u64
def Number := of 3#u8 0#u8 5#u64
def Local := of 14#u8 1#u8 5#u64

/-- The rows of the names that are defined and wanted. A target counts from 10. -/
def rows : linkage.Names (List Nat × List Nat) Unit where
  define w i _ := ok (w.1 ++ [i.val],w.2)
  want w i _ := ok (w.1,w.2 ++ [i.val])
  want_target w i _ := ok (.Ok (),(w.1,w.2 ++ [10+i.val]))

abbrev symbols := core.iter.traits.iterator.IteratorSliceIter (core.result.Result bald_macho_types.Nlist64 Unit)

/-- A local symbol, an undefined one, a definition and one that stands for another name. -/
def file : Slice (core.result.Result bald_macho_types.Nlist64 Unit) :=
  .from ([(14#u8,1#u8,5#u64),(1#u8,0#u8,0#u64),(15#u8,1#u8,5#u64),(11#u8,0#u8,9#u64)].map fun (t,s,v) => .Ok { n_strx := 1#u32, n_type := t, n_sect := s, n_desc := 0#u16, n_value := v }) (by simp; scalar_tac)

def Searched : Option (List Nat × List Nat) :=
  match (linkage.search symbols rows ⟨file,0⟩ ([],[])).match with
  | .ok (_,w) => some w
  | _ => none
/-- A name's bytes added up. -/
instance : Foreign Unit where
  function0 s := ok ⟨BitVec.ofNat 64 (s.val.map (·.val)).sum⟩

/-- What is kept of a symbol `_f` and one without a name. -/
def kept {T : Type} (f : Names → List T) : Option (List T) :=
  match (measure_names (.from [0#u8,95#u8,102#u8,0#u8] (by scalar_tac)) (.from [{ n_strx := 1#u32, n_type := 15#u8, n_sect := 1#u8, n_desc := 0#u16, n_value := 0#u64 },
    { n_strx := 0#u32, n_type := 15#u8, n_sect := 1#u8, n_desc := 0#u16, n_value := 0#u64 }] (by scalar_tac))).match with
  | .ok x => some (f x)
  | _ => none

def Lengths := kept fun x => x.lens.val.map (·.val)
def Starts := kept fun x => x.starts.val.map (·.val)
def Hashes := kept fun x => x.hashes.val.map (·.val)

end MachoLinkageCases

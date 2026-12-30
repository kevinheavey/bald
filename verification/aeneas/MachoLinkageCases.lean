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
end MachoLinkageCases

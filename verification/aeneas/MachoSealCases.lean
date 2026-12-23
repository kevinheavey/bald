import MachoSign

/-! Signatures with one page, and page hashes with a stand-in for SHA-256
that returns the length of its input. -/
open Aeneas Aeneas.Std Result bald_macho_sign
namespace MachoSealCases

instance : Foreign Unit where
  function0 s := ok (Array.repeat 32#usize ⟨s.len.bv.setWidth 8⟩)

def page : Slice (Array Std.U8 32#usize) := Array.to_slice (Array.repeat 1#usize (Array.repeat 32#usize 0#u8))

/-- The low byte of the hash offset, or none if the signature is refused. -/
def offset (ident : List Std.U8) (h : ident.length ≤ Std.Usize.max) (len : Std.Usize) : Option (Option Nat) :=
  match (encode (Slice.from ident h) len 100#u64 0#u64 0#u64 false page).match with
  | .ok (.Ok out) => some (out.val[39]?.map UScalar.val)
  | .ok (.Err _) => some none
  | _ => none

def SignOffset := offset [97#u8] (by scalar_tac) 100#usize
def SignName := offset [0#u8] (by scalar_tac) 100#usize
def SignLimit := offset [97#u8] (by scalar_tac) 101#usize

def zeros (n : Std.Usize) : Slice Std.U8 := Array.to_slice (Array.repeat n 0#u8)

def PageZero : Option Nat :=
  match (code_page_hash (zeros 4104#usize)).match with
  | .ok r => some r.val[0]!.val
  | _ => none

/-- The first bytes of two hashes after an edit of the second page. -/
def PageLast : Option (List Nat) :=
  match (rehash_pages (zeros 4100#usize) (Array.to_slice (Array.repeat 2#usize (Array.repeat 32#usize 9#u8)))
      ⟨4096#usize,4100#usize⟩).match with
  | .ok r => some (r.val.map fun h => h.val[0]!.val)
  | _ => none

/-- The first bytes of the hashes of all pages, cut between the first two. -/
def PagesAll : Option (List Nat) :=
  match (page_hashes (.mk (fun _ => .at 1 .whole .whole) id fun _ => .alone) (zeros 4100#usize)).match with
  | .ok r => some (r.val.map fun h => h.val[0]!.val)
  | _ => none

end MachoSealCases

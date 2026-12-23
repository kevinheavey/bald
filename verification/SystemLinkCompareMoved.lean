import SystemLinkAudit

/-! An incremental link can give a function a new place and leave a jump at its
old address. The old address then stays the address of the function, for pointers
and other modules. Calls may go to either place.

This finds such a jump and says where it leads. Whether the function is there is for
the comparison to check. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- The bytes at a file position. -/
def Holds (b : ByteArray) (p : Nat) (code : List Nat) : Prop :=
  ∀ i ∈ List.range code.length, bytes b (p+i) = code.getD i 0

instance (b p code) : Decidable (Holds b p code) := by unfold Holds; infer_instance

/-- Nothing can change these bytes, neither the loader nor the program. The
loader writes the places in `ws`. -/
def Fixed (v : View) (ws : List (Nat × Nat)) (a n flags : Nat) : Prop :=
  v.allows flags a n = true ∧
    (v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz) = false ∧
    ∀ w ∈ ws, w.1+w.2 ≤ a ∨ a+n ≤ w.1

/-- Where a jump instruction with this displacement leads from address `a`. -/
def jumpTarget (a displacement : Nat) : Nat :=
  (a+5+displacement+(if displacement < 2^31 then 0 else 2^64-2^32)) % 2^64

def landing (guarded : Bool) : List Nat := if guarded then [0xf3,0x0f,0x1e,0xfa] else []

/-- A jump that forwards calls. It touches no register, flag or memory. -/
structure Relay (v : View) (b : ByteArray) (ws : List (Nat × Nat)) where
  start : Nat
  /-- Whether indirect calls may land here if the processor checks them. -/
  guarded : Bool
  position : Nat
  body : Nat
  mapped : v.offset b start ((landing guarded).length+5) = some position
  code : Holds b position (landing guarded ++ [0xe9])
  leads : body = jumpTarget (start+(landing guarded).length) (number b (position+(landing guarded).length+1) 4)
  fixed : Fixed v ws start ((landing guarded).length+5) 5

variable {v : View} {ws : List (Nat × Nat)}

def Relay.size {b} (r : Relay v b ws) : Nat := (landing r.guarded).length+5

private def relayWith (b : ByteArray) (still : ∀ a n flags, Option (PLift (Fixed v ws a n flags))) (a : Nat) (guarded : Bool) : Option (Relay v b ws) :=
  match h : v.offset b a ((landing guarded).length+5) with
  | none => none
  | some p =>
    if code : Holds b p (landing guarded ++ [0xe9]) then
      (still a ((landing guarded).length+5) 5).map fun fixed => ⟨a,guarded,p,_,h,code,rfl,fixed.down⟩
    else none

/-- The relay at an address, if there is one. `still` finds out whether bytes can change. -/
def relayAt (b : ByteArray) (still : ∀ a n flags, Option (PLift (Fixed v ws a n flags))) (a : Nat) : Option (Relay v b ws) :=
  (relayWith b still a true).or (relayWith b still a false)

/-- The input has a jump here itself, perhaps through the GOT. Linkers relax that to a direct one. -/
def jumps (d : Contribution) (off : Nat) : Bool :=
  let has := fun p (l : List Nat) => (List.range l.length).all fun i => p+i < d.size && bytes d.data (p+i) == l.getD i 0
  let off := if has off (landing true) then off+4 else off
  let off := if has off [0xf2] then off+1 else off
  has off [0xe9] || has off [0xff,0x25]

/-- A reference to a place in a code section. -/
structure Entry (v : View) (b : ByteArray) (ws : List (Nat × Nat)) where
  atom : Nat
  /-- The place in the input section, and the address in the other file. -/
  off : Nat
  at_ : Nat
  relay : Option {r : Relay v b ws // r.start = at_}
  /-- Whether the program can see this address, or only calls it. -/
  taken : Bool
  /-- Something else says that this is a relay. -/
  forced : Bool := false

end SystemLink.Compare

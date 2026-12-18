import RelrFileHistory

-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
-- Record.relative represents comparison
-- of the source kind with the supplied relative kind.
namespace Relr.RustEdit.Mir
open History FileHistory Refinement Store

structure Stage where
  places : List Nat
  other : List Record
  writes : List Write

structure Result where
  status : Status
  writes : List Write
  remaining : Option (List Record)

def packable (r : Record) :=
  if r.relative then
    if r.symbol == 0 then (r.site &&& 1) == 0 else false
  else false

def retained (gone : Nat → Bool) (p : Nat) : Option Nat :=
  if !gone p then some p else none

def route (locate : Nat → Option Nat) (r : Record) : Option (Option Nat) :=
  if packable r then (locate r.site).map some else some none

def push (s : Stage) (r : Record) : Option Nat → Stage
  | none => { s with other := s.other ++ [r] }
  | some dest => { s with places := s.places ++ [r.site]
                          writes := s.writes ++ putAll [⟨dest, octets 8 (r.addend % 2^64)⟩] }

def consume (locate : Nat → Option Nat) : List Record → Stage → Bool × Stage
  | [], s => (true, s)
  | r :: rest, s =>
    match route locate r with
    | none => (false, s)
    | some action => consume locate rest (push s r action)

def publish (addr size a offset : Nat) (data : List Nat) (s : Stage) : Option Result :=
  if addr + 8 < 2^64 ∧ size + 8 < 2^64 then
    some ⟨.published data.length, s.writes ++ putAll
      [⟨addr + 8, octets 8 a⟩, ⟨size + 8, octets 8 data.length⟩, ⟨offset, data⟩], some s.other⟩
  else none

def finish (enc : List Nat → Option (List Nat)) (addr size a offset cap checkpoint : Nat)
    (s : Stage) : Option Result := do
  let words ← enc s.places
  if words.length * 8 < 2^64 then
    let bytes := words.bind (octets 8)
    if bytes.length ≤ cap then publish addr size a offset bytes s
    else some ⟨.tooLarge, s.writes.take checkpoint, none⟩
  else none

def rewrite (enc : List Nat → Option (List Nat)) (addr size a offset cap : Nat)
    (old : List Nat) (gone : Nat → Bool) (rs : List Record)
    (locate : Nat → Option Nat) (prior : List Write) : Option Result :=
  let init := Stage.mk (old.filterMap (retained gone)) [] prior
  let (ok, s) := consume locate rs init
  if ok then finish enc addr size a offset cap prior.length s
  else some ⟨.unmapped, s.writes.take prior.length, none⟩

end Relr.RustEdit.Mir

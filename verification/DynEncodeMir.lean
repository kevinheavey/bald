-- Version record contract for both Lean readers and the extracted Rust encoder.
import DynWriterMir

namespace Relr.Dynamic.Encode.Mir

open Writer

def aux (a : Aux) (last : Bool) :=
  octets 4 a.hash ++ octets 2 a.flags ++ octets 2 a.index ++
  octets 4 a.name ++ octets 4 (if last then 0 else 16)

def header (v : VerNeed) (last : Bool) :=
  let next := if last then 0 else (16 + 16 * (v.auxes.length % 2^32)) % 2^32
  octets 2 1 ++ octets 2 (v.auxes.length % 2^16) ++
    serialize 4 false [v.file, 16, next]

def versions (acc : List Nat) : List Aux → List Nat
  | [] => acc
  | a :: rest => versions (acc ++ aux a rest.isEmpty) rest

def libraries (acc : List Nat) : List VerNeed → List Nat
  | [] => acc
  | v :: rest => libraries (versions (acc ++ header v rest.isEmpty) v.auxes) rest

def encode (vs : List VerNeed) := (libraries [] vs, vs.length % 2^32)

end Relr.Dynamic.Encode.Mir

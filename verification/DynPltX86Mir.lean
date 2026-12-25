-- x86-64 PLT contract. By `contract` in aeneas/PltWriter.lean, Bald's writer stores these bytes at these places.
import DynEmitMir

namespace Relr.Dynamic.PltX86

structure Bases where
  plt : Nat
  bound : Nat
  got : Nat
  rel : Nat

def disp (target next : Nat) := (target + 2^64 - next) % 2^32

namespace Mir

def header (v : Bases) : Bool → List Nat
  | false => [255] ++ [53] ++ octets 4 (disp (v.got + 8) (v.plt + 6)) ++ [255] ++ [37] ++ octets 4 (disp (v.got + 16) (v.plt + 12)) ++ [144, 144, 144, 144]
  | true => [255, 53] ++ octets 4 (disp (v.got + 8) (v.plt + 6)) ++ [255, 37] ++ octets 4 (disp (v.got + 16) (v.plt + 12)) ++ [144, 144, 144, 144]

def entry (v : Bases) (i : Nat) : Bool → List Nat
  | false => [255] ++ [37] ++ octets 4 (disp (v.got + ((3 + i) * 8)) ((v.plt + ((1 + i) * 16)) + 6)) ++ [104] ++ octets 4 i ++ [233] ++ octets 4 (disp v.plt ((v.plt + ((1 + i) * 16)) + 16))
  | true => [243, 15, 30, 250, 255, 37] ++ octets 4 (disp (v.got + ((3 + i) * 8)) ((v.bound + (i * 16)) + 10)) ++ [102, 15, 31, 68, 0, 0]

def tailCode (v : Bases) (i : Nat) :=
  [243, 15, 30, 250, 104] ++ octets 4 i ++ [233] ++ octets 4 (disp v.plt (((v.plt + 16) + (i * 16)) + 14)) ++ [102, 144]

def cold (v : Bases) (i : Nat) : Bool → Nat
  | false => ((v.plt + ((1 + i) * 16)) + 6)
  | true => ((v.plt + 16) + (i * 16))

def locations (f : Bases) (i : Nat) : Bool → List Nat
  | false => [f.plt, (f.plt + ((1 + i) * 16)), (f.got + ((3 + i) * 8)), (f.rel + (i * 24))]
  | true => [f.plt, (f.bound + (i * 16)), ((f.plt + 16) + (i * 16)), (f.got + ((3 + i) * 8)), (f.rel + (i * 24))]

def fields (v : Bases) (i sym : Nat) (marked : Bool) : Bool → List Nat
  | false => Emit.Mir.fields (if marked then .jumpMarked v.got i sym v.plt else .jump v.got i sym)
  | true => [(v.got + ((3 + i) * 8)), ((sym <<< 32) ||| 7), if marked then ((v.bound + (i * 16)) + 4) else 0]

end Mir
end Relr.Dynamic.PltX86

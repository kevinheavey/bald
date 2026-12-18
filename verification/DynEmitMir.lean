-- ELF64 emission contract checked against Aeneas in control/Emit.lean.
import DynWriterMir

namespace Relr.Dynamic.Emit

inductive Request where
  | copy (site sym : Nat)
  | iplt (got i resolver : Nat)
  | ifunc (got i resolver : Nat)
  | indirect (got slot resolver : Nat)
  | relative (site resolver : Nat)
  | tpWord (site a : Nat)
  | jump (got i sym : Nat)
  | jumpMarked (got i sym plt : Nat)
  | ibt (got i sym : Nat)
  | ibtMarked (got i sym plt : Nat)
  | tp (got slot sym a : Nat)
  | tpLocal (got slot v base a : Nat)
  | dtp (got slot sym a : Nat)
  | moduleId (got slot sym : Nat)
  | moduleOff (got slot sym : Nat)
  | own (got slot : Nat)
  | ld (got slot : Nat)
  | desc (got slot sym : Nat)
  | descLocal (got slot v base : Nat)
  | fast (got slot sym : Nat)

structure Hooks where
  init : Option Nat
  fini : Option Nat
  pre : Option (Nat × Nat)
  ctors : Option (Nat × Nat)
  dtors : Option (Nat × Nat)

namespace Mir

def fields : Request → List Nat
  | .copy site sym => [site, ((sym <<< 32) ||| 5), 0]
  | .iplt got i resolver => [(got + (i * 8)), 37, resolver]
  | .ifunc got i resolver => [(got + (i * 8)), 37, resolver]
  | .indirect got slot resolver => [(got + slot), 37, resolver]
  | .relative site resolver => [site, 37, resolver]
  | .tpWord site a => [site, 18, a]
  | .jump got i sym => [(got + ((3 + i) * 8)), ((sym <<< 32) ||| 7), 0]
  | .jumpMarked got i sym plt => [(got + ((3 + i) * 8)), ((sym <<< 32) ||| 7), (plt + ((1 + i) * 16))]
  | .ibt got i sym => [(got + ((3 + i) * 8)), ((sym <<< 32) ||| 7), 0]
  | .ibtMarked got i sym plt => [(got + ((3 + i) * 8)), ((sym <<< 32) ||| 7), (((plt + 32) + (i * 16)) + 4)]
  | .tp got slot sym a => [((got + slot) % 2^64), ((sym <<< 32) ||| 18), a]
  | .tpLocal got slot v base a => [((got + slot) % 2^64), 18, ((((((v + 2^64 - base) % 2^64) + a) % 2^64) * 1) % 2^64)]
  | .dtp got slot sym a => [((got + slot) % 2^64), ((sym <<< 32) ||| 17), a]
  | .moduleId got slot sym => [((got + slot) % 2^64), ((sym <<< 32) ||| 16), 0]
  | .moduleOff got slot sym => [(((got + slot) % 2^64) + 8), ((sym <<< 32) ||| 17), 0]
  | .own got slot => [((got + slot) % 2^64), 16, 0]
  | .ld got slot => [((got + slot) % 2^64), 16, 0]
  | .desc got slot sym => [((got + slot) % 2^64), ((sym <<< 32) ||| 36), 0]
  | .descLocal got slot v base => [((got + slot) % 2^64), (0 ||| 36), ((v + 2^64 - base) % 2^64)]
  | .fast got slot sym => [(got + slot), ((sym <<< 32) ||| 18), 0]

def stores (p : Nat) : List Request → List Writer.Copy
  | [] => []
  | x :: xs =>
    ⟨p, p+24, serialize 8 false (fields x)⟩ :: stores (p+24) xs

def gotWord (got plt i : Nat) : Bool → Nat × Nat
  | false => (got + ((3 + i) * 8), ((plt + ((1 + i) * 16)) + 6))
  | true => (got + ((3 + i) * 8), plt)

def hooks (h : Hooks) : List (Nat × Nat) :=
  (h.init.toList.map fun x => (12, x)) ++
  (h.fini.toList.map fun x => (13, x)) ++
  (h.pre.toList.foldr (fun x tail => (32, x.1) :: (33, x.2) :: tail) []) ++
  (h.ctors.toList.foldr (fun x tail => (25, x.1) :: (27, x.2) :: tail) []) ++
  (h.dtors.toList.foldr (fun x tail => (26, x.1) :: (28, x.2) :: tail) [])

def dynamic (ds : List (Nat × Nat)) :=
  serialize 8 false (ds.foldr (fun d tail => d.1 :: d.2 :: tail) [])

end Mir
end Relr.Dynamic.Emit

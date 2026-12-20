import Reframe

/-! Exercise both sides of the search cutover and the original two
sections. Supply real map entries in place of the old lookup stubs. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Cutover

def word (n : Nat) : Std.U64 :=
  .ofNatCore (n % 2^64) (Nat.mod_lt _ (by decide))

def row (boundary i : Nat) : Section :=
  let a := 8*i
  let b := 12*i+9
  ⟨⟨word a,word (a+2),word (if i = 15 then boundary else a+6)⟩,
   ⟨word b,word (b+3),word (if i = 15 then 70+boundary else b+7)⟩,false⟩

def layout (n boundary : Nat) (fits : n ≤ Std.Usize.max) : Layout :=
  ⟨.from ((List.range n).map (row boundary)) (by simpa using fits),
    ⟨[],false⟩,⟨[],false⟩,0#u64⟩

def fixture : Layout :=
  ⟨.from [⟨⟨1#u64,3#u64,8#u64⟩,⟨30#u64,33#u64,38#u64⟩,false⟩,
          ⟨⟨10#u64,13#u64,40#u64⟩,⟨50#u64,52#u64,112#u64⟩,true⟩] (by simp; scalar_tac),
    ⟨[(15#u64,⟨0#u64,8#u64,6#u64⟩),(25#u64,⟨16#u64,8#u64,7#u64⟩)],true⟩,
    ⟨[(26#u64,⟨25#u64,4#u64⟩)],true⟩,60#u64⟩

def query (m : Layout) (q : Nat) : Option (Option Nat) :=
  match (offset m (word q)).match with
  | .ok v => some (v.map UScalar.val)
  | _ => none

def atSeam (n edge q : Nat) (fits : n ≤ Std.Usize.max := by scalar_tac) :=
  query (layout n edge fits) q

def WAS1 : Option (Option Nat) :=
  let sections : Slice Section := .from [row 128 15,row 128 16] (by simp; scalar_tac)
  match (reframe.select sections 128#u64).match with
  | .ok v => some (v.map fun s => s.new.start.val)
  | _ => none

def WAS1.caller := atSeam 33 126 258
def WAS1.field := query fixture 26
def WAS1.body := query fixture 25
def WAS1.last := query fixture 21
def WAS1.payload := query fixture 7

end Wasm.Cutover
open Wasm.Cutover

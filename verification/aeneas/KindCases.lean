import Kind

/-! Concrete observations of public results for the Rust fault checks.
These reduce independently of the universal theorems. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link

namespace Wasm.OutCases

def see {T : Type} (r : Result T) : Option T :=
  match r.match with
  | .ok v => some v
  | _ => none

def plain : Requests := ⟨false,false,false⟩
def rel : Requests := ⟨true,false,false⟩
def tab := table.Configured.Ready (.Defined false false)
def base : LinkOptions := ⟨.None,false,false,none,none,false,false,false,false⟩

def OutPie := (see (event ⟨false,false,true⟩ .NoPie)).map (·.pie)

def OutBoth := (see (output ⟨true,true,true⟩)).map fun
  | (_,.Err .PieWithBoth) => true
  | _ => false

def OutEntry := (see (details .Shared)).bind fun x => x.2.2.2.map fun s => s.val.length

def OutFull := (see (extent 4294967294#u64 1#u64 false)).map fun
  | .Ok _ => true
  | _ => false

def OutSlot := (see (address ⟨43#u64,46#u64⟩ 1#u64 19#u8)).map fun v =>
  v.2.2.map UScalar.val

def OutTable := (see (setup ⟨false,false,false⟩ rel false)).map fun
  | .Ok (.Ready .Imported) => true
  | _ => false

def OutMaximum := (see (policy (.Defined false false) false 19#u64)).map fun v =>
  v.2.2.map UScalar.val

def OutMemory :=
  (see (offer ⟨some (.Named (toStr "")),none⟩ true none)).map fun
    | ⟨some (.Named _),_⟩ => true
    | _ => false

def exampleMemory : memory.Binding Str := .Imported (.Named (toStr "a,b,c")) none

def dimensions (x : Bool × Option (Str × Str) × Option Str) :=
  x.2.1.map fun v => (v.1.val.length,v.2.val.length)

def OutComma := (see (imported exampleMemory)).bind dimensions
def OutCopy := (see (own exampleMemory >>= after)).bind dimensions

def OutThread :=
  (see (connection plain ⟨none,none⟩ ⟨false,false,false⟩ ⟨true,true⟩)).map fun
    | .Ok _ => true
    | _ => false

def OutOrder :=
  (see (explain ⟨some ⟨true,true,true⟩,true,true⟩)).bind fun v =>
    v.val.head?.map fun x => x.val.length

def reports (b : Aeneas.Std.Usize) :=
  see (limited (alloc.vec.Vec.from [toStr "1",toStr "2",toStr "3"]
    (by simp only [List.length_cons,List.length_nil]; scalar_tac)) b)

def OutLimit := (reports 0#usize).map (·.val.length)
def OutRead := (reports 1#usize).map (·.val.length)
def OutStop := (reports 1#usize).bind fun v => v.val[1]?.map fun s => decide (1 < s.val.length)

def OutStrip := (see (kind.debug .All)).map fun
  | .All => true
  | _ => false

def OutGc := (see (prepare base plain tab)).bind fun
  | .Ok v => some v.gc
  | _ => none

def OutEmpty := (see (prepare { base with entry := some (toStr "") } plain tab)).bind fun
  | .Ok v => some v.entry.isSome
  | _ => none

def OutDebug := (see (prepare { base with compress := true } plain tab)).map fun
  | .Ok _ => true
  | _ => false

def errors : Errors := ⟨{ base with compress := true },rel,false⟩

def OutRule := (see errors.rules).map fun v => (v.val.filter Prod.fst).length
def OutWorker :=
  (see (combine (some errors) (alloc.vec.Vec.from [toStr "jobs"]
    (by simp only [List.length_cons,List.length_nil]; scalar_tac)))).map (·.val.length)

end Wasm.OutCases

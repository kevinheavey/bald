import InputSelection

/-! Search two directories for small names, and scan short runs of options. -/
open Aeneas Aeneas.Std Result
open bald_input_selection wasm
namespace InputSelectionCases

abbrev Visit := Nat × List Nat

/-- A lookup that remembers its calls and finds only the listed files. -/
def look (present : List Visit) (seen : List Visit) (p : Std.Usize × Std.Str) : Result (Option (List Visit) × List Visit) :=
  let visit : Visit := (p.1.val,(Slice.val p.2).map (·.val))
  let seen := seen ++ [visit]
  ok (if visit ∈ present then some seen else none,seen)

def lookup (present : List Visit) : core.ops.function.FnMut (List Visit) (Std.Usize × Std.Str) (Option (List Visit)) :=
  ⟨⟨fun seen p => do let (r,_) ← look present seen p; ok r⟩,look present⟩

def dirs : Slice Std.Usize := Slice.from [0#usize,1#usize] (by simp; scalar_tac)
def copy : core.marker.Copy Std.Usize := ⟨⟨fun x => ok x,fun _ x => ok x⟩⟩
def text (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

/-- The calls up to the first match. -/
def search (present : List (Nat × String)) (word : Std.Str) (static : Bool) : Option (Option (List Visit)) :=
  match (bald_input_selection.find copy (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize)
      (lookup (present.map fun p => (p.1,text p.2))) dirs word static []).match with
  | .ok r => some r
  | _ => none

/-- Whether the calls are the ones listed. -/
def visits (present : List (Nat × String)) (word : Std.Str) (static : Bool) (calls : List (Nat × String)) : Bool :=
  search present word static == some (some (calls.map fun p => (p.1,text p.2)))

def SearchOrder := visits [(0,"libx.a"),(1,"libx.so")] (toStr "x") false [(0,"libx.so"),(0,"libx.a")]
def SearchStatic := visits [(0,"libx.so"),(1,"libx.a")] (toStr "x") true [(0,"libx.a"),(1,"libx.a")]
def SearchExact := visits [(1,"x")] (toStr ":x") false [(0,"x"),(1,"x")]
def SearchName := visits [(1,"libλ.so")] (toStr "λ") false [(0,"libλ.so"),(0,"libλ.a"),(1,"libλ.so")]

/-- The usual place after the three with the name of the target. -/
def SearchPlaces := match x86_64_dirs.match with | .ok a => a.val[3]? == some (toStr "/usr/lib/x86_64-linux-gnu64") | _ => false

/-- The order of a directory of the command, two usual ones and two of scripts. -/
def DirectoryLast : List (Option (Bool × Nat)) := [0#usize,1#usize,2#usize,3#usize,4#usize,5#usize].map fun n =>
  match (directory (⟨fun _ _ => ok 2#usize⟩ : core.ops.function.FnOnce Unit Unit Std.Usize) n 1#usize 3#usize ()).match with
  | .ok (some (.Given at_)) => some (true,at_.val)
  | .ok (some (.Usual at_)) => some (false,at_.val)
  | _ => none

def MarkerPlain := match (sysroot_marker (toStr "$SYSROO/lib")).match with | .ok n => some n.val | _ => none
def MarkerName := match (sysroot_marker (toStr "$SYSROOT/lib")).match with | .ok n => some n.val | _ => none

/-- A place for a name of a script, as numbers. -/
def spot : ScriptPlace Std.Usize Std.Usize Std.Usize → Nat × Nat
  | .Near a => (0,a.val)
  | .Here a => (1,a.val)
  | .Below d => (2,d.val)

def ask (present seen : List (Nat × Nat)) (p : ScriptPlace Std.Usize Std.Usize Std.Usize) :
    Result (Option (List (Nat × Nat)) × List (Nat × Nat)) :=
  let seen := seen ++ [spot p]
  ok (if spot p ∈ present then some seen else none,seen)

/-- The places up to the first match. -/
def PlaceHere : Option (List (Nat × Nat)) :=
  let present := [(1,8),(2,0)]
  match (find_script_input (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize)
      ⟨⟨fun seen p => do let (r,_) ← ask present seen p; ok r⟩,ask present⟩ 7#usize 8#usize dirs []).match with
  | .ok r => r
  | _ => none

/-- The directory of a script in the root directory. -/
def PlaceRoot : Option Nat := match (script_directory (toStr "//x.so")).match with | .ok n => some n.val | _ => none

def words (w : List Std.Str) : core.slice.iter.Iter Std.Str := ⟨if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _,0⟩

/-- The open scope, the words left and the inputs left after one option. -/
def scan (start : Option Std.Usize) (arg : Std.Str) (rest : List Std.Str) : Option (Option Nat × Nat × Nat) :=
  match (BinaryProbeScope.rejected_option (core.iter.traits.iterator.IteratorSliceIter Std.Str) ⟨start⟩ arg (words rest)
      (alloc.vec.Vec.from [1#u8,2#u8,3#u8] (by simp; scalar_tac))).match with
  | .ok (scope,rest,inputs) => some (scope.start.map (·.val),rest.slice.val.length - rest.i,inputs.val.length)
  | _ => none

def ScopeClose := scan (some 1#usize) (toStr "-belf") [toStr "a"]
def ScopeFormat := scan none (toStr "--format=binary") [toStr "a"]
def ScopeWord := scan none (toStr "-format") [toStr "binary",toStr "a"]

def take (spelling : Std.Str) (attached : Option Std.Str) (rest : List Std.Str) : Option (Nat × Nat) :=
  match (operand (core.iter.traits.iterator.IteratorSliceIter Std.Str) spelling attached (words rest)).match with
  | .ok (r,rest) => some (match r with | .Ok v => (Slice.val v).length | .Err .JoinedOnly => 100 | .Err .Missing => 200,rest.slice.val.length - rest.i)
  | _ => none

def OperandMissing := [take (toStr "--library") none [],take (toStr "--library") none [toStr "--"],
  take (toStr "--initial-memory") none [toStr "--"],take (toStr "--library") (some (toStr "")) [toStr "--"]]

def flag : Result Bool → Option Bool
  | r => match r.match with | .ok b => some b | _ => none

def SearchDefault := (flag (Search.OutputDefault.static_only true),flag (Search.OutputDefault.static_only false))
def MarkerOpens := flag (do let (b,_) ← Mode.start_lib ⟨.Static,true,false⟩; ok b)

end InputSelectionCases

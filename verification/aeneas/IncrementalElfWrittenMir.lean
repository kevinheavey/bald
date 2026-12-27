import Std

/-! Check the nonempty plan.thunks loop of rustc 1.100's apply::apply.
Run independently alongside IncrementalElfApplyCheck on the same file.
That reader checks the entry, put closure, empty-list exits, error cleanup
and finish. Here the Some arm must unpack its own (at,to), compute the
guard from the image, and pass the returned bytes to put at the source address.
Iterator semantics, the projection of a singleton list, allocation and
unwinding remain external. -/
namespace IncrementalElfWritten.Mir

private abbrev Read := Except String

/-- Block and temporary numbers in this slice shift past five checked
operations. The put closure was created after just the first two. -/
private def numbers (checked : Bool) (s : String) : String :=
  let shift (tag : String) (adjust : Nat → Nat) (text : String) :=
    match text.splitOn tag with
    | [] => text
    | first :: parts =>
      String.intercalate tag (first :: parts.map fun part =>
        match (part.takeWhile Char.isDigit).toString.toNat? with
        | none => part
        | some n => toString (adjust n) ++ (part.dropWhile Char.isDigit).toString)
  if checked then s else
    shift "bb" (fun n => if n < 40 then n else if n ≥ 370 then n - 7 else n - 5)
      (shift "_" (fun n => if n ≥ 321 then n - 5 else if n == 74 then n - 2 else n) s)

private def expect (checked : Bool) (body : String) (block : Nat) (instruction : String) : Read Unit := do
  let label := numbers checked s!"bb{block}"
  let [_,tail] := body.splitOn ("\n    " ++ label ++ ": {\n") | throw s!"missing or repeated {label}"
  let code :: _ :: _ := tail.splitOn "\n    }" | throw s!"unterminated {label}"
  let lines := code.splitOn "\n" |>.map fun line => line.trimAscii.toString
  let some last := lines.getLast? | throw s!"empty {label}"
  let text := String.intercalate " " (lines.dropLast ++ [(last.splitOn ", unwind").head!])
  let expected := numbers checked instruction
  unless text == expected do throw s!"{label} expected {expected}\nfound {text}"

def check (checked : Bool) (lib : String) : Read Unit := do
  let [_,tail] := lib.splitOn "\nfn apply::apply(" | throw "missing or repeated apply::apply"
  let body :: _ :: _ := tail.splitOn "\n}" | throw "unterminated apply::apply"
  let e := expect checked body
  let c := fun n s (ret : Nat) => e n (s ++ " -> [return: bb" ++ toString ret)
  let step := "(u64, u64)"
  c 287 ("_475 = &((*_5).5: std::vec::Vec<" ++ step ++ ">); " ++
    "_474 = <&Vec<" ++ step ++ "> as IntoIterator>::into_iter(move _475)") 298
  e 298 "_476 = move _474; goto -> bb299;"
  c 299 "_478 = &mut _476; _477 = <std::slice::Iter<'_, (u64, u64)> as Iterator>::next(copy _478)" 300
  e 300 "_479 = discriminant(_477); switchInt(move _479) -> [0: bb302, 1: bb301, otherwise: bb4];"
  c 301 ("_539 = no_retag copy ((_477 as Some).0: &(u64, u64)); _480 = copy ((*_539).0: u64); " ++
    "_540 = no_retag copy ((_477 as Some).0: &(u64, u64)); _481 = copy ((*_540).1: u64); " ++
    "_484 = &mut _74; _493 = <Image<'_> as Deref>::deref(copy _2)") 303
  c 303 ("_492 = copy ((*_493).5: bald_elf_replace_arch::LandingPadPolicy); " ++
    "_491 = LandingPadPolicy::required(move _492)") 304
  c 304 "_490 = Machine::thunk(copy _11, move _491, copy _480, copy _481)" 305
  c 305 "_489 = <Result<Vec<u8>, String> as Try>::branch(move _490)" 306
  e 306 "_494 = discriminant(_489); switchInt(move _494) -> [0: bb307, 1: bb308, otherwise: bb4];"
  c 307 ("_496 = move ((_489 as Continue).0: std::vec::Vec<u8>); _488 = move _496; _487 = &_488; " ++
    "_486 = <Vec<u8> as Deref>::deref(copy _487)") 309
  let residual := "std::result::Result<!, std::string::String>); _0 = " ++
    "<Result<Applied, String> as FromResidual<Result<!, String>>>::from_residual"
  c 308 ("_495 = move ((_489 as Break).0: " ++ residual ++ "(copy _495)") 391
  e 391 "goto -> bb361;"
  c 309 ("_485 = (copy _10, copy _480, copy _486); _483 = " ++
    "<{closure@crates/bald-elf-replace/src/apply.rs:91:19: 91:68} as FnMut<(&mut Writes, u64, &[u8])>>::call_mut" ++
    "(move _484, move _485)") 310
  c 310 "_482 = <Result<(), String> as Try>::branch(move _483)" 311
  e 311 "_497 = discriminant(_482); switchInt(move _497) -> [0: bb312, 1: bb313, otherwise: bb4];"
  c 312 "drop(_488)" 299
  c 313 ("_498 = move ((_482 as Break).0: " ++ residual ++ "(copy _498)") 314
  c 314 "drop(_488)" 361

/-- Check both failure edges, argument order, forwarding address,
payload, and continuation on the exact compiler output above. -/
def controls (checked : Bool) (lib : String) : Read Unit := do
  for (site,bad) in [
      ("move _491, copy _480, copy _481", "move _491, copy _481, copy _480"),
      ("[0: bb307, 1: bb308", "[0: bb307, 1: bb307"),
      ("_485 = (copy _10, copy _480", "_485 = (copy _10, copy _481"),
      ("copy _480, copy _486", "copy _480, copy _494"),
      ("[0: bb312, 1: bb313", "[0: bb312, 1: bb312"),
      ("drop(_488) -> [return: bb299", "drop(_488) -> [return: bb302")] do
    let changed := lib.replace (numbers checked site) (numbers checked bad)
    if changed == lib then throw s!"missing mutation site {site}"
    if let .ok _ := check checked changed then throw s!"mutation accepted at {site}"

end IncrementalElfWritten.Mir

def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "expected mode and elf-replace MIR")
  unless mode == "checked" || mode == "unchecked" do throw (IO.userError "unknown mode")
  let lib ← IO.FS.readFile path
  let checked := mode == "checked"
  let run := IncrementalElfWritten.Mir.check checked lib *> IncrementalElfWritten.Mir.controls checked lib
  match run with
  | .error msg => throw (IO.userError msg)
  | .ok _ => IO.println s!"{mode} thunk loop matched, six mutations rejected"

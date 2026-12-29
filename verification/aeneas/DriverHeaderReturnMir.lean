/-! Focused rustc 1.100 MIR control for the success path modelled by
DriverHeaderReturn.copy. Compare the whole sequence of basic blocks of
put, including both failure edges. This checks call sites and operands,
not the semantics of the library calls. Run on each profile with

    cargo rustc --locked --lib --no-default-features -p bald-output-program-headers -- --emit=mir=$OUT/headers.mir
    lean -DwarningAsError=true --run verification/aeneas/DriverHeaderReturnMir.lean "$OUT/headers.mir"
-/
namespace DriverHeaderReturn.Mir

private def call (n : Nat) (rhs : String) (dest : Nat) :=
  s!"_{n} = {rhs} -> [return: bb{dest}, unwind continue];"

private def slice (n : Nat) (rhs : String) (dest : Nat) :=
  call n ("bytemuck::core::slice::<impl [u8]>::" ++ rhs) dest

private def blocks : List (List String) :=
  [["_7 = PtrMetadata(copy _2);","_8 = PtrMetadata(copy _3);",
    call 6 "bytemuck::core::num::<impl usize>::checked_add(move _7, move _8)" 1],
   [call 5 "<Option<usize> as anyhow::Context<usize, !>>::context::<&str>(move _6, const \"ELF header-table range overflows\")" 2],
   [call 4 "<Result<usize, anyhow::Error> as Try>::branch(move _5)" 3],
   ["_9 = discriminant(_4);","switchInt(move _9) -> [0: bb5, 1: bb6, otherwise: bb4];"],
   ["unreachable;"],
   ["_11 = copy ((_4 as Continue).0: usize);","_15 = RangeTo::<usize> { end: copy _11 };",
    slice 14 "get_mut::<RangeTo<usize>>(copy _1, move _15)" 8],
   ["_10 = move ((_4 as Break).0: std::result::Result<!, anyhow::Error>);",
    call 0 "<Result<(), anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _10)" 14],
   ["_0 = Result::<(), anyhow::Error>::Err(move _12);","goto -> bb14;"],
   ["_16 = discriminant(_14);","switchInt(move _16) -> [1: bb9, 0: bb10, otherwise: bb4];"],
   ["_13 = move ((_14 as Some).0: &mut [u8]);","_20 = PtrMetadata(copy _2);",
    slice 19 "split_at_mut(copy _13, move _20)" 11],
   [call 12 "missing(const \"ELF header tables exceed the output image\")" 7],
   ["_17 = move (_19.0: &mut [u8]);","_18 = move (_19.1: &mut [u8]);",
    slice 21 "copy_from_slice(copy _17, copy _2)" 12],
   [slice 22 "copy_from_slice(copy _18, copy _3)" 13],
   ["_0 = Result::<(), anyhow::Error>::Ok(const ());","goto -> bb14;"],
   ["return;"]]

def check (mir : String) : Bool := Id.run do
  let [_,rest] := mir.splitOn "\nfn put(_1: &mut [u8], _2: &[u8], _3: &[u8]) -> Result<(), anyhow::Error> {" | return false
  let some body := (rest.splitOn "\n}").head? | return false
  let lines := (body.splitOn "\n").map fun line => line.trimAscii.toString
  let actual := (lines.dropWhile fun line => !line.startsWith "bb").filter (· != "")
  return actual == (blocks.zipIdx.flatMap fun (b,i) => ["bb" ++ toString i ++ ": {"] ++ b ++ ["}"])

end DriverHeaderReturn.Mir

open DriverHeaderReturn.Mir in
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected program headers MIR")
  let mir ← IO.FS.readFile file
  unless check mir do throw (IO.userError "put differs from the two-copy projection")
  for (src,dst) in [("checked_add(move _7, move _8)", "checked_add(move _7, move _7)"),
      ("end: copy _11", "end: copy _7"), ("_20 = PtrMetadata(copy _2)", "_20 = PtrMetadata(copy _3)"),
      ("copy _17, copy _2", "copy _18, copy _2"), ("copy _18, copy _3", "copy _18, copy _2")] do
    if check (mir.replace src dst) then throw (IO.userError s!"mutation accepted at {src}")
  IO.println s!"{file} matches put, five mutations rejected"

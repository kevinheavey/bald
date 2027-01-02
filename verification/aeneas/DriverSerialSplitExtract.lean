/-!
Run lean --run DriverSerialSplitExtract.lean INPUT DriverSerialSplitBody.lean
on each profile's separate Mode.generate output. Use the extractor from
verification/driver_serial_caller.py with the following Mode.extract entry
for NAME (labels keeps joins in the debug loop).

dict(labels=True, roots=["crate::parts::split"],
     include=CALLER["include"] + ["bald_elf_types::SHF_EXECINSTR",
       "bald_input_relocations::LENGTH_SHIFT", "bald_input_relocations::FIRST_RANGE",
       "bald_input_relocations::_::get", "bald_input_relocations::RelaTables",
       "bald_reloc_records::Relocations", "bald_reloc_records::_::len"],
     opaque=["crate::parts::code_part", "crate::parts::pc_start"])

Share the caller's types. Keep the translated slot read, count, constants,
policy tests and both early returns. Only the two surviving tails use the
original split hook. No Rayon or debug-loop declarations are needed.
-/

private def cut (s sep : String) : IO (String × String) := do
  let [a,b] := s.splitOn sep | throw (IO.userError s!"expected one occurrence of {sep}")
  return (a,b)

private def block (s start : String) : IO String := do
  let (_,rest) ← cut s start
  return start ++ (rest.splitOn "\n\n").head! ++ "\n\n"

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected input and output paths")
  let text ← IO.FS.readFile src
  let shift ← block text "def bald_input_relocations.LENGTH_SHIFT :"
  let first ← block text "def bald_input_relocations.FIRST_RANGE :"
  let tables ← block text "structure bald_input_relocations.RelaTables where"
  let get ← block text "def bald_input_relocations.RelaTables.get\n"
  let len ← block text "def bald_reloc_records.Relocations.len\n"
  let minRows ← block text "def parts.split.MIN :"
  let shares ← block text "def parts.split.SHARES :"
  let (_,body) ← cut text "\ndef parts.split\n"
  let (guards,code) ← cut body "                        let r1 ←\n"
  let (_,debug) ← cut code "\n            else\n              if workers < 2#usize"
  let (_,last) ← cut debug "\n      else ok none\n"
  unless last.trimAscii == "end bald_output_apply_x86_64_section".toSlice do
    throw (IO.userError "unexpected end of split")
  let (before,after) ← cut guards "bald_input_relocations.RelaTables.get obj.relas"
  let (above,below) ← cut after "parts.split.closure.Insts.CoreOpsFunctionFnMutTupleShared7LazyRelocationsU32"
  let (test,dispatch) ← cut below "rayon_core.current_num_threads"
  let (head,tail) ← cut before "(par : bald_par.Par)"
  let (signature,reads) ← cut tail "alloc.vec.Vec Part"
  IO.FS.writeFile dst ("import DriverSerialCallerApply
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
namespace DriverSerialSplit
" ++ shift ++ first ++ (tables ++ get).replace "bald_input_relocations.RelaTables" "Tables" ++
    len.replace "bald_reloc_records.Relocations.len" "rowCount" ++ minRows ++ shares ++ "
variable {σ : Type} [Foreign σ] [ForeignCalls σ] [hooks : DriverSerialCaller.Rust.Hooks σ]

structure Reads (σ : Type) [Foreign σ] where
  unpack : bald_input_relocations.RelaTables → Tables
  target : bald_input_relocations.lazy.LazyRelocations → Std.U32
  workers : Std.Usize

def key (env : Reads σ) :
    core.ops.function.FnMut Unit bald_input_relocations.lazy.LazyRelocations Std.U32 where
  FnOnceInst := ⟨fun _ x => ok (env.target x)⟩
  call_mut _ x := ok (env.target x, ())

def split (env : Reads σ)
" ++ head ++ "(par : hooks.Par)" ++ signature ++ "alloc.vec.Vec DriverSerialCaller.Rust.Part" ++
    reads ++ "Tables.get (env.unpack obj.relas)" ++
    above.replace "bald_reloc_records.Relocations.len" "rowCount" ++
    "(key env)" ++ test ++ "ok env.workers" ++ dispatch ++
    "                        hooks.split par job len obj layout
            else hooks.split par job len obj layout
      else ok none
end DriverSerialSplit
")

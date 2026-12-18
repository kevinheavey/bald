import Control_bald_output_dyn_meta
import Control_bald_elf_hash
import DynIndexMir
import Decision
import Scalar

/-! GNU hash table stores. Evaluate the typed data dependencies at the
per-export cut. The hash, symbol ordinal, table shape and old bloom word
are the inputs. The array update and loop properties are in DynIndex. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_output_dyn_meta Control_bald_elf_hash
open Relr.Dynamic.Index.Mir Observe

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace HashWriter

private def shift : Arg := .read "bald_elf_hash::GNU_HASH_SHIFT2" .u32

structure Row where
  bucket : Nat
  symbol : Nat
  word : Nat
  bloom : Nat
  fingerprint : Nat
  deriving Repr, DecidableEq

def row (t : Table) (s : Shape) (k h old : Nat) : Option Row := do
  let some (.use (.int .u32 (.ofNat n))) := at? data_fn_shift 0 "_0" | none
  let e ← Math.run t [
      ("_385",h), ("_293.nbucket",s.buckets), ("_282",s.bits), ("_296",s.words),
      ("_238",s.first), ("_384",k), ("bald_elf_hash::GNU_HASH_SHIFT2",n),
      ("(*_455)",old)] [
    (298, ["_395","_396","_394"]), (310, ["_424","_425","_426"]),
    (331, ["_446","_447","_445","_444","_449","_450","_448","_443",
      "_453","_454","_452","_451","_457"]),
    (332, ["(*_455)","_461","_460","_462","_459","_458","_465"])]
  -- The second index_mut addresses the word just updated by the first.
  let e ← Math.run t (("(*_463)", ← e.lookup "(*_455)") :: e)
    [(333, ["(*_463)","_475","_476","_474"])]
  return ⟨← e.lookup "_394", ← e.lookup "_426", ← e.lookup "_443",
    ← e.lookup "(*_463)", ← e.lookup "_474"⟩

theorem values (s : Shape) (k h old : Nat) :
    row data_fn_hash s k h old = some ⟨bucketOf s h, s.first + k, wordOf s h,
      old ||| (1 <<< bitA s h) ||| (1 <<< bitB s h), h &&& (2^32-2)⟩ := by
  rfl

private def add (p : String) (n : Nat) : Rhs :=
  .binary (.add .panic) (.copy p .usize) (.int .usize n)
private def put (buf pos : String) (v : Arg) : Rhs :=
  .call "bald_binary_read::endian::ByteOrder::put_at" [.move buf .other, .move pos .usize, v]

theorem sites :
    writes data_fn_descending [(0, "_0", .binary .gt (.move "_4" .u32) (.move "_5" .u32))] ∧
    writes data_fn_word [(0, "_0", .call "core::num::{usize}::checked_sub"
      [.move "_4" .usize, .int .usize 1])] ∧
    writes data_fn_hash [
      (256, "_297", .use (.copy "_293.mask_words" .u32)),
      (256, "_296", .cast .usize (.move "_297" .u32)),
      (266, "_328", .use (.copy "_293.nbucket" .u32)),
      (266, "_325", put "_326" "_327" (.move "_328" .u32)),
      (267, "_333", add "_332" 4), (267, "_334", .use (.copy "_236" .u32)),
      (267, "_329", put "_330" "_331" (.move "_334" .u32)),
      (268, "_339", add "_338" 8), (268, "_340", .use (.copy "_293.mask_words" .u32)),
      (268, "_335", put "_336" "_337" (.move "_340" .u32)),
      (269, "_345", add "_344" 12), (269, "_341", put "_342" "_343" shift),
      (270, "_348", add "_347" 16),
      (270, "_354", .binary (.mul .panic) (.copy "_352" .usize) (.copy "_353" .usize)),
      (270, "_360", .binary (.mul .panic) (.int .usize 4) (.copy "_359" .usize)),
      (277, "_477", .binary .ne (.move "_478" .usize) (.int .usize 0)),
      (278, "_484", .binary (.sub .panic) (.copy "_483" .usize) (.int .usize 1)),
      (278, "_485", .binary (.mul .panic) (.copy "_482" .usize) (.int .usize 4)),
      (278, "_535", .binary .or (.copy "(*_1)[copy _479]" .u8) (.int .u8 1)),
      (307, "_409", .binary .ne (.move "_410" .usize) (.int .usize 0)),
      (308, "_416", .binary (.sub .panic) (.copy "_415" .usize) (.int .usize 1)),
      (308, "_417", .binary (.mul .panic) (.copy "_414" .usize) (.int .usize 4)),
      (308, "_536", .binary .or (.copy "(*_1)[copy _411]" .u8) (.int .u8 1)),
      (315, "_438", .binary (.mul .panic) (.int .usize 4) (.copy "_436" .usize)),
      (315, "_431", put "_432" "_433" (.move "_440" .u32)),
      (331, "_457", .use (.copy "_443" .usize)),
      (332, "_465", .use (.copy "_443" .usize)),
      (333, "_472", .binary (.mul .panic) (.copy "_471" .usize) (.int .usize 4)),
      (333, "_466", put "_467" "_468" (.move "_474" .u32))] := by
  decide +kernel

end HashWriter

def main : IO Unit := do
  require fn_hash [(255,"::new"), (256,"::table_size"), (262,"::section_start"),
    (272,"::fill"), (298,"::is_some_and"), (305,"::ne"), (331,"::index_mut"), (332,"::index_mut")]
  decisions "hash source" fn_chain 1 (fun b =>
    [(1, bit (b 0)), (5,"Continue"), (10,"Continue"), (43,"Continue"), (48,"Continue")])
    (fun b => if b 0 then "string" else "cached")
    [(11,"::gnu_hash_cstr","string"),(49,"(*_43).gnu","cached")] {} [1]
  sequences "hash export" fn_hash 5 (fun b =>
    [(296,residual (b 0)), (299,bit (b 1)), (306,bit (b 2)), (307,bit (b 3)), (313,residual (b 4))])
    (fun b => if b 0 then ["missing"] else if b 1 then ["unordered"] else
      (if b 2 && b 3 then ["end"] else []) ++
      (if b 2 && b 4 then ["overflow"] else
        (if b 2 then ["head"] else []) ++ ["previous","bit A","bit B","chain"]))
    [(335,"::from_residual","missing"), (303,"::Err","unordered"), (308,"const 1u8","end"),
     (317,"::from_residual","overflow"), (315,"::put_at","head"),
     (331,"_376 = move","previous"), (332,"(*_455) =","bit A"), (333,"(*_463) =","bit B"),
     (333,"::put_at","chain")] {entry := 294, stop := [275]} [296,299,306,307,313]
  sequences "hash finish" fn_hash 1 (fun b => [(277,bit (b 0))])
    (fun b => if b 0 then ["end"] else []) [(278,"const 1u8","end")]
    {entry := 277, stop := [285]} [277]
  require fn_hash [(290,"::to_le_bytes"), (292,"::copy_from_slice")]
  IO.println "Checked GNU hash headers, bloom words, bucket transitions and chain ends."

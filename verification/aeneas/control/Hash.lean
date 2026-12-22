import Control_bald_output_dyn_meta
import Control_bald_elf_hash
import DynIndexMir
import Decision
import Operands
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
      ("_394",h), ("_301.nbucket",s.buckets), ("_290",s.bits), ("_304",s.words),
      ("_246",s.first), ("_393",k), ("bald_elf_hash::GNU_HASH_SHIFT2",n),
      ("(*_466)",old)] [
    (284, ["_404","_405","_403"]), (297, ["_435","_436","_437"]),
    (318, ["_457","_458","_456","_455","_460","_461","_459","_454",
      "_464","_465","_463","_462","_468"]),
    (319, ["(*_466)","_472","_471","_473","_470","_469","_476"])]
  -- The second index_mut addresses the word just updated by the first.
  let e ← Math.run t (("(*_474)", ← e.lookup "(*_466)") :: e)
    [(320, ["(*_474)","_486","_487","_485"])]
  return ⟨← e.lookup "_403", ← e.lookup "_437", ← e.lookup "_454",
    ← e.lookup "(*_474)", ← e.lookup "_485"⟩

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
      (240, "_305", .use (.copy "_301.mask_words" .u32)),
      (240, "_304", .cast .usize (.move "_305" .u32)),
      (251, "_337", .use (.copy "_301.nbucket" .u32)),
      (251, "_334", put "_335" "_336" (.move "_337" .u32)),
      (252, "_342", add "_341" 4), (252, "_343", .use (.copy "_244" .u32)),
      (252, "_338", put "_339" "_340" (.move "_343" .u32)),
      (253, "_348", add "_347" 8), (253, "_349", .use (.copy "_301.mask_words" .u32)),
      (253, "_344", put "_345" "_346" (.move "_349" .u32)),
      (254, "_354", add "_353" 12), (254, "_350", put "_351" "_352" shift),
      (255, "_357", add "_356" 16),
      (255, "_363", .binary (.mul .panic) (.copy "_361" .usize) (.copy "_362" .usize)),
      (255, "_369", .binary (.mul .panic) (.int .usize 4) (.copy "_368" .usize)),
      (262, "_488", .binary .ne (.move "_489" .usize) (.int .usize 0)),
      (263, "_497", .binary (.sub .panic) (.copy "_496" .usize) (.int .usize 1)),
      (263, "_498", .binary (.mul .panic) (.copy "_495" .usize) (.int .usize 4)),
      (263, "_490", imageByte "_491" "_492"),
      (264, "(*_490)", .binary .or (.copy "(*_490)" .u8) (.int .u8 1)),
      (293, "_418", .binary .ne (.move "_419" .usize) (.int .usize 0)),
      (294, "_427", .binary (.sub .panic) (.copy "_426" .usize) (.int .usize 1)),
      (294, "_428", .binary (.mul .panic) (.copy "_425" .usize) (.int .usize 4)),
      (294, "_420", imageByte "_421" "_422"),
      (295, "(*_420)", .binary .or (.copy "(*_420)" .u8) (.int .u8 1)),
      (302, "_449", .binary (.mul .panic) (.int .usize 4) (.copy "_447" .usize)),
      (302, "_442", put "_443" "_444" (.move "_451" .u32)),
      (318, "_468", .use (.copy "_454" .usize)),
      (319, "_476", .use (.copy "_454" .usize)),
      (320, "_483", .binary (.mul .panic) (.copy "_482" .usize) (.int .usize 4)),
      (320, "_477", put "_478" "_479" (.move "_485" .u32))] := by
  decide +kernel

end HashWriter

def main : IO Unit := do
  require fn_hash [(239,"::new"), (240,"::table_size"), (247,"::section_start"),
    (257,"::fill"), (284,"::is_some_and"), (291,"::ne"), (318,"::index_mut"), (319,"::index_mut")]
  decisions "hash source" fn_chain 1 (fun b =>
    [(1, bit (b 0)), (5,"Continue"), (10,"Continue"), (43,"Continue"), (48,"Continue")])
    (fun b => if b 0 then "string" else "cached")
    [(11,"::gnu_hash_cstr","string"),(49,"(*_43).gnu","cached")] {} [1]
  sequences "hash export" fn_hash 5 (fun b =>
    [(282,residual (b 0)), (285,bit (b 1)), (292,bit (b 2)), (293,bit (b 3)), (300,residual (b 4))])
    (fun b => if b 0 then ["missing"] else if b 1 then ["unordered"] else
      (if b 2 && b 3 then ["end"] else []) ++
      (if b 2 && b 4 then ["overflow"] else
        (if b 2 then ["head"] else []) ++ ["previous","bit A","bit B","chain"]))
    [(322,"::from_residual","missing"), (289,"::Err","unordered"), (295,"const 1u8","end"),
     (304,"::from_residual","overflow"), (302,"::put_at","head"),
     (318,"_385 = move","previous"), (319,"(*_466) =","bit A"), (320,"(*_474) =","bit B"),
     (320,"::put_at","chain")] {entry := 280, stop := [260]} [282,285,292,293,300]
  sequences "hash finish" fn_hash 1 (fun b => [(262,bit (b 0))])
    (fun b => if b 0 then ["end"] else []) [(264,"const 1u8","end")]
    {entry := 262, stop := [270]} [262]
  require fn_hash [(276,"::to_le_bytes"), (278,"::copy_from_slice")]
  IO.println "Checked GNU hash headers, bloom words, bucket transitions and chain ends."

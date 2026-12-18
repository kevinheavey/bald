import Decision
import Operands
import DynBackendAuthMir
import Control_bald_pauth_data
import Control_bald_pauth_relr
import Control_bald_aarch64_pauth
import Control_bald_aarch64_pauth_got
import Control_bald_aarch64_auth_relr

/-! Check classification and the two ways of writing an authenticated relocation.
The generated functions in DynAuthRefines handle the numeric packing and retry tests. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Backend.Auth
open Control_bald_pauth_data Control_bald_aarch64_pauth Control_bald_aarch64_pauth_got

namespace AuthPaths
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def ty (code : String) : Arg :=
  .read ("bald_aarch64_pauth::R_AARCH64_AUTH_" ++ code) .u32

private def extend (x : String) : Rhs :=
  .call "core::convert::num::{impl core::convert::From<u32> for u64}::from" [.move x .u32]

def records (t : Table) := writes t [
  (1,"_5",.construct "()<u64, u32>" none [.int .u64 0,ty "RELATIVE"]),
  (8,"_5",.construct "()<u64, u32>" none [.move "_8" .u64,ty "ABS64"]),
  (22,"_5",.construct "()<u64, u32>" none [.int .u64 0,ty "ABS64"]),
  (23,"_5",.construct "()<u64, u32>" none [.int .u64 0,ty "IRELATIVE"]),
  (24,"_3",.use (.copy "_5.0" .u64)), (24,"_4",.use (.copy "_5.1" .u32)),
  (24,"_22",.use (.copy "_1.address" .u64)), (24,"_25",.use (.copy "_3" .u64)),
  (24,"_24",.binary (.shl .panic) (.move "_25" .u64) (.int .i32 32)),
  (24,"_27",.use (.copy "_4" .u32)), (24,"_26",extend "_27"),
  (25,"_23",.binary .or (.move "_24" .u64) (.move "_26" .u64)),
  (25,"_29",.use (.copy "_1.addend" .u64)), (25,"_28",.cast .i64 (.move "_29" .u64)),
  (25,"_21",.construct "bald_elf_abi::Rela" none [.move "_22" .u64,.move "_23" .u64,.move "_28" .i64])]

private def choice (name addend : String) : Rhs :=
  .construct "()<u32, u64, i64>" none [ty name,.int .u64 0,.move addend .i64]

def got (t : Table) := writes t [
  (54,"_63",.construct "()<u32, u64, i64>" none [ty "GLOB_DAT",.move "_66" .u64,.int .i64 0]),
  (57,"_63",choice "RELATIVE" "_72"), (60,"_63",choice "IRELATIVE" "_75"),
  (63,"_63",choice "ABS64" "_79"), (65,"_63",choice "RELATIVE" "_83"),
  (68,"_60",.use (.copy "_63.0" .u32)), (68,"_61",.use (.copy "_63.1" .u64)),
  (68,"_62",.use (.copy "_63.2" .i64)), (68,"_93",.use (.copy "_2.got_addr" .u64)),
  (68,"_94",.use (.copy "_14" .u64)), (68,"_95",.binary (.add .panic) (.copy "_93" .u64) (.copy "_94" .u64)),
  (68,"_92",.use (.move "_95" .u64)), (68,"_98",.use (.copy "_61" .u64)),
  (68,"_97",.binary (.shl .panic) (.move "_98" .u64) (.int .i32 32)),
  (68,"_100",.use (.copy "_60" .u32)), (68,"_99",extend "_100"),
  (69,"_96",.binary .or (.move "_97" .u64) (.move "_99" .u64)),
  (69,"_101",.use (.copy "_62" .i64)),
  (69,"_91",.construct "bald_elf_abi::Rela" none [.move "_92" .u64,.move "_96" .u64,.move "_101" .i64])]

def patch (t : Table) := writes t [
  (22,"_63",.use (.copy "_9" .u64)),
  (22,"_62",.binary .and (.move "_63" .u64) (.int .u64 (Mir.patch (2^64-1) 0))),
  (22,"_66",.use (.copy "_10" .u64)), (22,"_65",.cast .u32 (.move "_66" .u64)),
  (22,"_64",extend "_65"), (23,"_61",.binary .or (.move "_62" .u64) (.move "_64" .u64)),
  (23,"_58",.call "bald_pauth_relr::write_word"
    [.move "_59" .other,.move "_60" .u64,.move "_61" .u64,.move "_67" .bool])]

private def code (t : Table) (k : Kind) := writes t [(0,"_0",.use (.int .u32 (Mir.code k)))]

theorem encoding : code data_fn_absCode .absolute && code data_fn_absCode .symbolic &&
    code data_fn_relCode .relative && code data_fn_ifuncCode .ifunc && code data_fn_globCode .glob &&
    records data_fn_relocation && got data_fn_write && patch Control_bald_pauth_relr.data_fn_patch := by
  decide +kernel

def classify : IO Unit := do
  require fn_classify [(1,"const 0usize"),(6,".first_global"),(14,"::contains"),(21,"::is_ok"),
    (24,"::script_symbol"),(25,"::is_some_and"),(32,"GF_INTERPOSABLE"),(46,"::is_undef"),
    (50,"STT_GNU_IFUNC"),(52,"::is_abs")]
  decisions "AUTH definition" fn_classify 3
    (fun b => [(47,bit (b 0)),(50,bit (b 1)),(53,bit (b 2))])
    (fun b => Mir.defSite (b 0) (b 1) (b 2))
    [(48,"::Null",.null),(51,"::Ifunc",.ifunc),(54,"::Absolute",.absolute),(55,"::Relative",.relative)]
    {entry := 46} [47,50,53]
  decisions "linker definition" fn_classify 2
    (fun b => [(22,bit (b 0)),(26,bit (b 1))]) (fun b => Mir.linker (b 0) (b 1))
    [(23,"::Absolute",.absolute),(27,"::Ifunc",.ifunc),(29,"::Relative",.relative)]
    {entry := 19} [22,26]
  decisions "weak definition" fn_classify 1 (fun b => [(32,bit (b 0))]) (fun b => Mir.weak (b 0))
    [(33,"::Symbolic",.symbolic),(35,"::Null",.null)] {entry := 31} [32]
  for name in ["Section","Common","LinkerDefined","Absolute","WeakUndef","DeferredUndef","DiscardedCommon"] do
    decisions "AUTH priority" fn_classify 10
      (fun b => [(1,bit (b 0)),(6,bit (b 1)),(12,arm (b 2) "Dynamic" "*"),(15,bit (b 3)),
                 (17,name),(22,bit (b 4)),(26,bit (b 5)),(32,bit (b 6)),
                 (47,bit (b 7)),(50,bit (b 8)),(53,bit (b 9))])
      (fun b =>
        let origin := Mir.defSite (b 7) (b 8) (b 9)
        let other := match name with
          | "Section" => origin
          | "Common" => .relative
          | "LinkerDefined" => Mir.linker (b 4) (b 5)
          | "WeakUndef" => Mir.weak (b 6)
          | "DeferredUndef" => .null
          | _ => .absolute
        Mir.priority (b 0) (b 1) (b 2) (b 3) origin other)
      [(2,"::Absolute",.absolute),(13,"::Symbolic",.symbolic),(16,"::Symbolic",.symbolic),
       (23,"::Absolute",.absolute),(27,"::Ifunc",.ifunc),(29,"::Relative",.relative),
       (30,"::Absolute",.absolute),(33,"::Symbolic",.symbolic),(35,"::Null",.null),
       (36,"::Absolute",.absolute),(48,"::Null",.null),(51,"::Ifunc",.ifunc),
       (54,"::Absolute",.absolute),(55,"::Relative",.relative)] {}
      ([1,12,15] ++ if name == "Section" then [] else [6])

def writesAuth : IO Unit := do
  require fn_write [(10,".undefined"),(11,".bound"),(49,".bound"),(58,".ifunc"),(61,".absolute")]
  sequences "omit undefined GOT" fn_write 2
    (fun b => [(10,bit (b 0)),(11,bit (b 1))])
    (fun b => if Mir.keep (b 0) (b 1) then [true] else [])
    [(13,".ifunc",true)] {entry := 10, stop := [13,89]} [10,11]
  decisions "GOT kind" fn_write 4
    (fun b => [(49,bit (b 0)),(50,"Global"),(56,arm (b 1) "Some" "*"),(58,bit (b 2)),(61,bit (b 3))])
    (fun b => Mir.gotKind (b 0) (b 1) (b 2) (b 3))
    [(54,"AUTH_GLOB_DAT",.glob),(57,"AUTH_RELATIVE",.relative),(60,"AUTH_IRELATIVE",.ifunc),
      (63,"AUTH_ABS64",.absolute),(65,"AUTH_RELATIVE",.relative)] {entry := 49,stop := [68]} [49,56,58,61]
  for (name,k) in [("Relative",Kind.relative),("Symbolic",.symbolic),("Absolute",.absolute),
      ("Ifunc",.ifunc),("Null",.null)] do
    decisions "data kind" fn_relocation 1
      (fun b => [(0,name),(5,residual (b 0))])
      (fun b => if k == .symbolic && b 0 then none else some k)
      [(1,"AUTH_RELATIVE",some .relative),(8,"AUTH_ABS64",some .symbolic),(10,"::from_residual",none),
       (22,"AUTH_ABS64",some .absolute),(23,"AUTH_IRELATIVE",some .ifunc),(27,"::None",some .null)] {}
      (if k == .symbolic then [5] else [])
  rejectChanges data_fn_relocation records [
    (22,"_5",.construct "()<u64, u32>" none [.int .u64 0,ty "RELATIVE"]),
    (24,"_24",.binary (.shl .panic) (.move "_25" .u64) (.int .i32 31))]
  rejectChanges data_fn_write got [(63,"_63",choice "RELATIVE" "_79")]
  rejectChanges Control_bald_pauth_relr.data_fn_patch patch [
    (22,"_62",.binary .and (.move "_63" .u64) (.int .u64 4294967295)),
    (22,"_65",.cast .u16 (.move "_66" .u64))]

def pack : IO Unit := do
  decisions "remaining RELA" fn_remaining 2
    (fun b => [(0,bit (b 0)),(2,bit (b 1))]) (fun b => Mir.compress (b 0) (b 1))
    [(3,"::None",true),(5,"::relocation",false)] {} [0,2]
  decisions "data packing" fn_packable 3
    (fun b => [(1,bit (b 0)),(2,bit (b 1)),(3,bit (b 2))])
    (fun b => Mir.packData (b 0) (if b 1 then 2 else 1) (if b 2 then 0 else 1) true)
    [(4,"::try_from",true),(10,"const false",false)] {} [1,2,3]
  decisions "GOT packing" fn_packed 2
    (fun b => [(0,bit (b 0)),(2,bit (b 1))])
    (fun b => Mir.packGot (b 0) (if b 1 then 1041 else 0) 0 true)
    [(3,"::packable",true),(7,"const false",false)] {} [0,2]
  decisions "GOT address" Control_bald_aarch64_auth_relr.fn_packable 1
    (fun b => [(0,bit (b 0))]) (fun b => Mir.packGot true 1041 (if b 0 then 0 else 1) true)
    [(1,"::try_from",true),(5,"const false",false)] {} [0]
  let h := Control_bald_aarch64_auth_relr.fn_hints
  decisions "fallback" h 1 (fun b => [(0,bit (b 0))])
    (fun b => Mir.shrink (b 0) 0 0)
    [(1,"const true",true),(2," < ",false)] {stop := [3]} [0]
  decisions "repeat" h 2 (fun b => [(10,bit (b 0)),(11,bit (b 1))])
    (fun b => Mir.fits (b 0) (b 1) 0 0)
    [(12," <= ",true),(15,"const false",false)] {entry := 10} [10,11]

end AuthPaths

def main : IO Unit := do
  AuthPaths.classify
  AuthPaths.writesAuth
  AuthPaths.pack
  IO.println "Checked AArch64 AUTH classification, data and GOT records, schema patches and RELR fallback."

import Limits

/-! Executable observations of the public operations. Aeneas failure
is distinct from a valid descriptor and from a Rust rejection. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.LimitCases

deriving instance BEq for PageSize
deriving instance BEq for LimitError

inductive View where
  | pass (lo : Std.U64) (hi : Option Std.U64) (page : PageSize) (wide shared : Bool)
  | bad (messages : List LimitError)
deriving BEq

def run (config : MemoryConfig) (base : Std.U64) (wide shared pic : Bool) : Option View :=
  match (evaluate config base wide shared pic).match with
  | .ok (.Err v) => some (.bad v.val)
  | .ok (.Ok m) => match (observe m).match with
    | .ok (i,g,p,w,s) => some (.pass i g p w s)
    | _ => none
  | _ => none

abbrev Request := core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner
def one : Request := ⟨⟨1#u64,by decide⟩⟩
def block : Request := ⟨⟨65536#u64,by decide⟩⟩

def five (w : Bool) :=
  run ⟨.Standard,1#u64,some one,.Bytes one⟩ 65536#u64 w false false
def LimitCursor :=
  run ⟨.Byte,1#u64,some one,.Automatic⟩ 18446744073709551615#u64 true false false
def LimitRequest := five false
def LimitCeiling :=
  run ⟨.Standard,0#u64,none,.Bytes block⟩ 65537#u64 false false false
def LimitLower := five true
def LimitZero := run ⟨.Standard,0#u64,none,.Fixed⟩ 0#u64 false false false
def LimitPic := run ⟨.Standard,0#u64,none,.Automatic⟩ 1#u64 true true true
def LimitPages := run ⟨.Byte,0#u64,none,.Automatic⟩ 4294967296#u64 false false false
def LimitLast := run ⟨.Byte,0#u64,none,.Automatic⟩ 4294967295#u64 false false false
def LimitList := LimitPages
def LimitFormat := run ⟨.Byte,0#u64,none,.Automatic⟩ 17179869185#u64 true true true
def LimitBytes := match (sizes ⟨1#u64,.Unbounded,.Standard,false⟩).match with
  | .ok s => some s
  | _ => none

end Wasm.LimitCases
open Wasm.LimitCases

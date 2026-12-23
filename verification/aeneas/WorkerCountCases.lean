import LldLtoOptions

/-! A few operands of `--threads`, `--thinlto-jobs` and `--lto-partitions`. -/
open Aeneas Aeneas.Std Result
open bald_lld_lto_options
namespace WorkerCountCases

/-- The linker's count, or 2000000 for an unreadable operand and 1000000 for one above the limit. -/
def linker (word : Str) : Option (Option Nat) :=
  match (wasm.Requests.linker_workers 16#usize ⟨some word,none,none⟩).match with
  | .ok (.Ok n) => some (n.map (·.val))
  | .ok (.Err (.Invalid _)) => some (some 2000000)
  | .ok (.Err (.AboveLimit _)) => some (some 1000000)
  | _ => none

/-- The kind of a ThinLTO request with its count: inherit, default, all, count. -/
def jobs (threads own : Option Str) : Option (Nat × Nat) :=
  match (wasm.Requests.backend ⟨threads,own,none⟩ none).match with
  | .ok (.Ok b) => some (match b.jobs with | .Inherit => (0,0) | .BackendDefault => (1,0) | .All => (2,0) | .Count n => (3,n.inner.val.val))
  | .ok (.Err (.ZeroPartitions _)) => some (4,0)
  | .ok (.Err (.InvalidJobs _)) => some (5,0)
  | _ => none

def OctalLinker := linker (toStr "010")
def LinkerLimit := [linker (toStr "16"),linker (toStr "17")]
def LinkerZero := linker (toStr "0x0")
def DecimalJobs := jobs (some (toStr "010")) none
def OwnJobs := jobs (some (toStr "0x2")) (some (toStr "3"))
def EmptyJobs := jobs none (some (toStr ""))
def SignedJobs := jobs none (some (toStr "+1"))

def partitions (word : Str) : Option (Option Nat) :=
  match (wasm.Requests.partition_count ⟨none,none,some word⟩).match with
  | .ok (.Ok n) => some (n.map (·.val))
  | .ok (.Err _) => some none
  | _ => none

def PartitionBits := [partitions (toStr "4294967297"),partitions (toStr "-1")]

def ZeroPartitions := match (wasm.Requests.backend ⟨none,some (toStr "+"),none⟩ (some 0#u32)).match with
  | .ok (.Err (.ZeroPartitions (some _))) => some 1
  | .ok (.Err (.ZeroPartitions none)) => some 2
  | .ok (.Err (.InvalidJobs _)) => some 3
  | _ => none

end WorkerCountCases

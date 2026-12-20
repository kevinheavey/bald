import CliDeferred

/-! Concrete ELF LLD slots. The corpus uses canonical decimal operands and
one malformed token per slot. Other numeric syntaxes are outside the replay. -/
namespace CliSlots
open CliDeferred

inductive Slot where
  | threads | limit | style
  deriving DecidableEq

structure Choice where
  slot : Slot
  result : Except String String

def parse (w : String) : Option Choice := do
  let [key, value] := w.splitOn "=" | none
  match key with
  | "--threads" =>
    let count := value.toNat?.getD 0
    return ⟨.threads, if count ≥ 1 && count ≤ 4096 then .ok s!"Some({count})"
      else .error s!"--threads: expected a count in 1..=4096, got {value}"⟩
  | "--error-limit" =>
    return ⟨.limit, match value.toNat? with
      | some n => .ok (toString n)
      | none => .error s!"--error-limit: number expected, but got {value}"⟩
  | "--hash-style" =>
    return ⟨.style, match value with
      | "sysv" => .ok "Sysv"
      | "gnu" => .ok "Gnu"
      | "both" => .ok "Both"
      | _ => .error s!"unknown hash style: {value}"⟩
  | _ => none

def validate (c : Choice) : Occurrence Slot String :=
  (c.slot, match c.result with | .error msg => some msg | .ok _ => none)

def selected (history : List Choice) (slot : Slot) (fallback : String) : String :=
  match history.reverse.find? (fun c => c.slot == slot) with
  | some ⟨_, .ok v⟩ => v
  | _ => fallback

def predict (cs : List Choice) : String :=
  match (survivors (cs.map validate)).head? with
  | some (_, e) => "error " ++ e
  | none => String.intercalate " " ["Executable a.out", selected cs .threads "None",
      selected cs .limit "20", selected cs .style "Both"]

end CliSlots

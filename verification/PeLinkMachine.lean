namespace PeLink

inductive Machine where
  | i386 | x64 | arm64
  deriving DecidableEq, Repr, Inhabited

/-- Bytes in a pointer. -/
def Machine.width : Machine → Nat
  | .i386 => 4
  | .x64 | .arm64 => 8

def Machine.name : Machine → String
  | .i386 => "i386"
  | .x64 => "x64"
  | .arm64 => "ARM64"

/-- The symbol of a C function or variable. Those of i386 start with an underscore. -/
def Machine.decorate (m : Machine) (name : String) : String := if m = .i386 then "_" ++ name else name

end PeLink

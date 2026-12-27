import Std

namespace DriverCommandInit

/-- Direct PC pair, after argv preparation. The bridge to DriverGnuDomain
checks the spelling independently for each strip policy. -/
def pair (strip : Bool) : List String :=
  ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z", "noexecstack", "-o", "out", "a.o", "b.o"]

end DriverCommandInit

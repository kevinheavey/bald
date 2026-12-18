import DynBackendMir

/-! AArch64 authentication decisions checked against the extracted data, GOT and RELR routines. -/
namespace Relr.Dynamic.Backend.Auth

inductive Kind where
  | relative | symbolic | absolute | ifunc | null | glob
  deriving Repr, DecidableEq

def fits (x : Int) := decide (-(2^31) ≤ signed x ∧ signed x < 2^31)

namespace Mir

def defSite (undef isIfunc absolute : Bool) : Kind :=
  (if undef then .null else (if isIfunc then .ifunc else (if absolute then .absolute else .relative)))

def linker (assigned scriptIfunc : Bool) : Kind :=
  (if assigned then .absolute else (if scriptIfunc then .ifunc else .relative))

def weak (interpose : Bool) : Kind :=
  (if interpose then .symbolic else .null)

def priority (zero global dynamic preempt : Bool) (origin other : Kind) : Kind :=
  (if zero then .absolute else (if global then (if dynamic then .symbolic else (if preempt then .symbolic else other)) else origin))

def gotKind (bound pointer ifunc absolute : Bool) : Kind :=
  (if bound then .glob else (if pointer then .relative else (if ifunc then .ifunc else (if absolute then .absolute else .relative))))

def keep (undef bound : Bool) : Bool :=
  (if undef then bound else true)

def packData (relative : Bool) (align address : Nat) (fits : Bool) : Bool :=
  (relative && ((decide (2 ≤ align)) && ((address % 2 == 0) && fits)))

def packGot (backed : Bool) (code address : Nat) (fits : Bool) : Bool :=
  (backed && ((code == 1041) && ((address % 2 == 0) && fits)))

def compress (active packable : Bool) : Bool :=
  (active && packable)

def shrink (fallback : Bool) (previous current : Nat) : Bool :=
  (fallback || (decide (current < previous)))

def fits (count stable : Bool) (available required : Nat) : Bool :=
  (count && (stable && (decide (required ≤ available))))

def patch (schema value : Nat) : Nat :=
  (schema &&& 18446744069414584320) ||| (value % 2^32)

def code : Kind → Nat
  | .relative => 1041
  | .absolute => 580
  | .symbolic => 580
  | .ifunc => 1044
  | .null => 0
  | .glob => 1042

end Mir

structure Hints where
  bytes : Nat
  count : Nat
  fallback : Bool
  deriving Repr, DecidableEq

def retry (h : Hints) (bytes count : Nat) : Hints × Bool :=
  let f := Mir.shrink h.fallback h.count count
  let next : Hints := ⟨if f then 0 else max h.bytes bytes,if f then 0 else count,f⟩
  (next,Mir.fits (next.count == h.count) (f == h.fallback) h.bytes bytes)

end Relr.Dynamic.Backend.Auth

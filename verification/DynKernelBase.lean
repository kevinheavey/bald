import RelrMapping

/-! Linux ELF loader interface, 4 KiB pages. Error values are unsigned
64-bit encodings. The caller supplies VM results and protection bits. -/
namespace Relr.Dynamic.Kernel

def down (v : Nat) := v / 4096 * 4096
def up (v : Nat) := (v + 4095) / 4096 * 4096
def offset (v : Nat) := v % 4096

structure Env where
  returned : Nat
  taskSize : Nat
  brkError : Nat
  clearFails : Bool
  write : Bool
  execute : Bool

def bad (env : Env) (a : Nat) := decide (env.taskSize ≤ a)
def fault : Nat := 2^64 - 14

inductive Event where
  | file (hint size off : Nat)
  | unmap (start size : Nat)
  | clear (start size : Nat)
  | anon (start size exec : Nat)
  deriving Repr, DecidableEq

end Relr.Dynamic.Kernel

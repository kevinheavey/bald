/-! Read signed displacements directly from ELF instruction words.
These decoders are shared by placement recovery and the encoding proofs. -/
namespace LinkReference.AArch64

def branchDelta (inst : Nat) : Int :=
  let imm : Int := inst % 67108864
  (if imm < 33554432 then imm else imm - 67108864) * 4

def pageDelta (inst : Nat) : Int :=
  let imm : Int := ↑((inst / 32 % 524288) * 4 + inst / 536870912 % 4)
  if imm < 1048576 then imm else imm - 2097152

def pageScale : Nat → Nat
  | 284 => 2 | 285 => 4 | 286 | 312 => 8 | 299 => 16 | _ => 1

def pageAddress (pc hi lo code : Nat) : Int :=
  (↑(pc/4096) + pageDelta hi)*4096 + ↑(lo/1024%4096*pageScale code)

def scaledDelta (w width : Nat) : Int :=
  let raw : Int := ↑(w / 32 % 2^width)
  (if raw < 2^(width-1) then raw else raw - 2^width) * 4

end LinkReference.AArch64

namespace LinkReference.RiscV

def jalDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 2147483648 * 1048576 + w / 4096 % 256 * 4096 +
    w / 1048576 % 2 * 2048 + w / 2097152 % 1024 * 2)
  if raw < 1048576 then raw else raw - 2097152

def pairDelta (a b : Nat) : Int :=
  let hi : Int := ↑(a / 4096)
  let lo : Int := ↑(b / 1048576)
  (if hi < 524288 then hi else hi - 1048576) * 4096 +
    (if lo < 2048 then lo else lo - 4096)

def storeImmediate (w : Nat) : Nat := w / 33554432 * 32 + w / 128 % 32

def addressDelta (hi lo : Nat) (store : Bool) :=
  pairDelta hi (if store then storeImmediate lo * 1048576 else lo)

def branchDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 2147483648 * 4096 + w / 128 % 2 * 2048 +
    w / 33554432 % 64 * 32 + w / 256 % 16 * 2)
  if raw < 4096 then raw else raw - 8192

def cbDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 4096 % 2 * 256 + w / 32 % 4 * 64 +
    w / 4 % 2 * 32 + w / 1024 % 4 * 8 + w / 8 % 4 * 2)
  if raw < 256 then raw else raw - 512

def liValue (w : Nat) : Int :=
  let raw : Int := ↑(w / 4096 % 2 * 32 + w / 4 % 32)
  if raw < 32 then raw else raw-64

def cjDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 4096 % 2 * 2048 + w / 256 % 2 * 1024 +
    w / 512 % 4 * 256 + w / 64 % 2 * 128 + w / 128 % 2 * 64 +
    w / 4 % 2 * 32 + w / 2048 % 2 * 16 + w / 8 % 8 * 2)
  if raw < 2048 then raw else raw - 4096

end LinkReference.RiscV

-- Integer field specifications shared by the Aeneas proofs and the native replay.
import Std

namespace Relr.Dynamic.PltArch.Rust

def rv (narrow : Bool) (pc slot : Int) : List Int :=
  let v := slot - pc
  [0xe17 + ((v + 2048) / 4096 % 1048576) * 4096,
   (if narrow then 0xe2e03 else 0xe3e03) + v % 4096 * 1048576, 0xe0367, 0x13]

def la (narrow : Bool) (pc slot : Int) : List Int :=
  let hi := ((slot + 2048) / 4096 - pc / 4096) % 1048576
  [0x1a00000f + hi % 1048576 * 32,
   (if narrow then 0x288001ef else 0x28c001ef) + slot % 4096 * 1024, 0x4c0001ed, 0x2a0000]

def a64 (pc slot : Int) : List Int :=
  let v := slot / 4096 - pc / 4096
  [0x90000000 + 16 + v % 4 * 536870912 + v / 4 % 524288 * 32,
   0xf9400000 + 17 + 16*32 + slot % 4096 / 8 * 1024,
   0x91000000 + 16 + 16*32 + slot % 4096 * 1024, 0xd61f0220]

def arm (long : Bool) (entry slot : Int) : List Int :=
  let d := (slot - (entry + 12)) % 4294967296
  let tail := [0xe28cca00 + d / 4096 % 256, 0xe5bcf000 + d % 4096]
  0x46c04778 :: (if long then [0xe28fc200 + d / 268435456, 0xe28cc600 + d / 1048576 % 256]
    else [0xe28fc600 + d / 1048576]) ++ tail

def ha (v : Int) := (v + 32768) / 65536 % 65536

def p32 (pc slot : Int) : List Int :=
  let v := slot - (pc + 8)
  [0x3d6c0000 + ha v, 0x396b0000 + v % 65536]

def toc (v1 : Bool) (base slot : Int) : List Int :=
  let v := slot - base
  if v1 then [0x3d620000 + ha v, 0x396b0000 + v % 65536]
  else [0x3d820000 + ha v, 0xe98c0000 + v % 65536 / 4 * 4]

def branch (pc tail : Int) := 0x48000000 + (tail - pc) % 67108864 / 4 * 4

def power10 (pc slot : Int) : List Int :=
  let v := slot - pc
  [0x4100000 + v / 65536 % 262144, 0xe5800000 + v % 65536]

def sparc (plt pc : Int) : List Int :=
  [0x3000000 + (pc - plt) % 4194304,
   0x30680000 + (plt + 32 - (pc + 4)) / 4 % 524288]

def large (pc data : Int) := 0xc25be000 + (data - (pc + 4)) % 8192

def sh (pic : Bool) (got i : Int) : List Int :=
  let off := (3 + i) * 4
  [0xd004, (if pic then off else got + off) % 4294967296, i * 12 % 4294967296]

def s390 (pc slot : Int) : List Int :=
  [0xc0, 0x10,
   (slot - pc) / 2 % 4294967296]

def m68 (pc slot : Int) : List Int :=
  [0x4e, 0xfb, 0x1, 0x71, (slot - (pc + 8)) % 4294967296]

def x86 (pic : Bool) (got i plt entry bytes : Int) : List Int :=
  let off := (3+i)*4
  [0xff, if pic then 0xa3 else 0x25, (if pic then off else got+off) % 4294967296,
   0x68, (i*8) % 4294967296, 0xe9, (plt - (entry + bytes)) % 4294967296]

def x86Size (ibt separate : Bool) : Int :=
  if separate then 14 else if ibt then 24 else 16

def retpoline (pic : Bool) (plt entry : Int) : List Int :=
  let load := if pic then 7 else 6
  let spin := if pic then 18 else 17
  [(plt+32-(entry+load+5)) % 4294967296, (plt+spin-(entry+load+10)) % 4294967296,
   (plt-(entry+load+20)) % 4294967296]

def armOp (first plus : Bool) (byte k : Int) :=
  let op : Int := if first then (if plus then 0xe28fc000 else 0xe24fc000)
                  else (if plus then 0xe28cc000 else 0xe24cc000)
  op + ((32 - k*2) / 2 % 16) * 256 + byte

def armLast (l : Int) :=
  if l ≥ 0 then 0xe5bcf000 + l else 0xe53cf000 - l

def armFits (l : Int) := -0xfff ≤ l ∧ l ≤ 0xfff

end Relr.Dynamic.PltArch.Rust

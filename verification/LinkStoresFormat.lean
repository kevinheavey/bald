import RelrElf

/-! Both replacement entry points record the ordered queue before the
first write. The mode word distinguishes the regular and repeated paths. -/
namespace LinkStores
open Relr.Store Relr.Elf

def decode (data : ByteArray) (size : Nat) : Except String (List Write) := do
  if data.size < 24 || number data 0 8 > 1 || number data 8 8 != size then
    throw "wrong mapped extent"
  let count := number data 16 8
  if count*16 + 24 > data.size then throw "oversized queue"
  let mut pos := 24
  let mut ws := []
  for _ in [:count] do
    let off := number data pos 8
    let len := number data (pos+8) 8
    pos := pos+16
    if pos+len > data.size || off+len > size then throw "invalid write"
    ws := Write.mk off (read (bytes data) pos len) :: ws
    pos := pos+len
  if pos != data.size then throw "trailing write"
  return ws.reverse

end LinkStores

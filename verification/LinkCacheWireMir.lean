-- Cache stamp contract shared with the Aeneas refinement proof.
import RelrCodec

namespace LinkCacheWire

structure Metadata where
  size : Fin (256 ^ 8)
  mtime_ns : Fin (256 ^ 8)
  inode : Fin (256 ^ 8)
  device : Fin (256 ^ 8)
  ctime_ns : Fin (256 ^ 8)
  deriving DecidableEq

def stamp (m : Metadata) : List Nat :=
  Relr.serialize 8 false [m.size, m.mtime_ns, m.inode, m.device, m.ctime_ns]

-- None denotes failed metadata lookup or failure to read the side file.
def intact (stat : Option Metadata) (regular : Bool) (saved : Option (List Nat)) : Bool :=
  (stat.filter (fun _ => regular)).any fun m =>
    saved.any fun bytes => bytes == stamp m

end LinkCacheWire

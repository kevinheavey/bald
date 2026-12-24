import LayoutLinkerNames

/-! The values of six names in one image. -/
open Aeneas Aeneas.Std Result bald_layout_linker_names
namespace ImageNamesCases

private def octets (n : String) : List Std.U8 := n.toList.map fun c => UScalar.ofNatCore (c.toNat % 256) (Nat.mod_lt _ (by decide))

def ImageData : List (Option Nat) :=
  let edges : ImageEdges := ⟨some 1#u64,2#u64,3#u64,4#u64,5#u64,6#u64,false⟩
  ["_end","_edata","_etext","__bss_start","__ehdr_start","main"].map fun n =>
    if h : (octets n).length ≤ Usize.max then
      match (ImageEdges.value edges (.from (octets n) h)).match with
      | .ok v => v.map (·.val)
      | _ => none
    else none

end ImageNamesCases

import LayoutBinNames
import LayoutDefaultNames

/-! The output sections of constructor lists and a few other names. -/
open Aeneas Aeneas.Std Result
namespace OrphanNamesCases

instance : bald_layout_bin_names.Foreign Unit where
  function0 := bald_layout_default_names.small_name
  function1 := bald_layout_default_names.gnu_extra_output_name
  function2 := bald_layout_default_names.output_name
  function3 := fun _ => ok false

def shown (text : String) : String :=
  let key : Slice Std.U8 := .from ((text.toList.take 30).map fun c => ⟨BitVec.ofNat 8 c.toNat⟩) (by simp; scalar_tac)
  match (bald_layout_bin_names.default_orphan_name (σ := Unit) (Slice.new _) 62#u16 key ⟨true,false,false,false,false,false,true⟩).match with
  | .ok y => String.ofList (y.val.map fun x => Char.ofNat x.val)
  | _ => "failed"

def LegacyList := [".ctors.65535",".dtors",".stub",".gnu.linkonce.s.x"].map shown

end OrphanNamesCases

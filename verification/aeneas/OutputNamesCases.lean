import LayoutDefaultNames

/-! The output sections of a few names. -/
open Aeneas Aeneas.Std Result bald_layout_default_names
namespace OutputNamesCases

def shown (text : String) : String :=
  let key : Slice Std.U8 := .from ((text.toList.take 30).map fun c => ⟨BitVec.ofNat 8 c.toNat⟩) (by simp; scalar_tac)
  match (output_name key).match with
  | .ok y => String.ofList (y.val.map fun x => Char.ofNat x.val)
  | _ => "failed"

def NameOrder := [".data.rel.ro.x",".data.relro",".datax"].map shown
def NameKind := [".gnu.linkonce.tb.x",".gnu.linkonce.t.x",".gnu.linkonce.q.x"].map shown

end OutputNamesCases

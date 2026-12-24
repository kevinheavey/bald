import LayoutDefaultNames

/-! The output sections of a few names. -/
open Aeneas Aeneas.Std Result bald_layout_default_names
namespace OutputNamesCases

def key (text : String) : Slice Std.U8 := .from ((text.toList.take 30).map fun c => ⟨BitVec.ofNat 8 c.toNat⟩) (by simp; scalar_tac)

def shown' (run : Result (Slice Std.U8)) : String :=
  match run.match with
  | .ok y => String.ofList (y.val.map fun x => Char.ofNat x.val)
  | _ => "failed"

def shown (text : String) : String := shown' (output_name (key text))

def NameOrder := [".data.rel.ro.x",".data.relro",".datax"].map shown
def NameKind := [".gnu.linkonce.tb.x",".gnu.linkonce.t.x",".gnu.linkonce.q.x"].map shown

def StubName := [".stub",".stub.x",".gnu_extab_entry"].map (fun text => shown' (gnu_extra_output_name (key text))) ++
  [match (small_name (key ".sdata.x") 62#u16 false false).match with | .ok none => "none" | _ => "failed"]

end OutputNamesCases

import PeExportRequest

/-! What some values of `/export` ask for. -/
open Aeneas Aeneas.Std Result bald_pe_export_request
namespace ExportWordCases

private def bytes (s : String) : Slice Std.U8 :=
  let l := s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)
  if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)

private def spelled (v : alloc.vec.Vec Std.U8) : String := String.ofList (v.val.map fun (b : Std.U8) => Char.ofNat b.val)

private def asked (s : String) : String :=
  match (parse_export (bytes s) (bytes "a.obj")).match with
  | .ok (.Ok r) =>
    let n := match r.numbering with | .Auto => "" | .Named n => s!"@{n.inner.val.val}" | .Noname n => s!"#{n.inner.val.val}" | .GnuAutoNoname => "#"
    let mark := fun (b : Bool) (s : String) => if b then s else ""
    s!"{spelled r.name}{match r.destination with | .Local => "=" | .Forwarder => ">"}{spelled r.target}{n}{mark r.data " data"}{mark r.private " private"}{mark r.constant " constant"}"
  | .ok (.Err _) => "no"
  | _ => "fail"

def AskedNames : List String := ["f","f=g","f=a.b.c","=f","=a.b","f=","f=a=b","f=.g"].map asked

def AskedMarks : List String := ["f,data","f,@3,DATA,private","f,noname","f,constant,","f,,data"].map asked
def AskedOrdinals : List String := ["f,@010","f,@0x1F,noname","f,@3,@4","f,@0"].map asked
def AskedForward : List String := ["f=a.b","f=g"].map asked
def AskedMore : List String := ["f,data,private"].map asked

end ExportWordCases

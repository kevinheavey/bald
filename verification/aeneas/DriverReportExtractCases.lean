import DriverReportExtractSample

open Aeneas Aeneas.Std Result bald_resolve_walk region DriverReportExtractSample
namespace DriverReportExtractCases

def observe (first second : Std.U16) (left right : Std.U32) : Option (List Nat) :=
  let c := sink (object false first left) (object true second right)
  match (Clashes.Insts.Bald_resolve_walkReport.report c globalX 1#usize 2#usize ⟨false⟩).match with
  | .ok out =>
    match out.errors.val,out.places.val with
    | [],[] => some []
    | [e],[⟨.Ok (a,b),f,s⟩] =>
      some [match e.kind with | .Duplicate => 1 | _ => 0,a.val,b.val,f.val,s.val]
    | _,_ => none
  | _ => none

def ReportKind := observe 1#u16 1#u16 0#u32 0#u32
def ReportPlaces := ReportKind
def ReportOrdinary := ReportKind
def ReportRight := observe 1#u16 1#u16 0#u32 32#u32
def ReportLeft := observe 1#u16 1#u16 32#u32 0#u32
def ReportAbsolute := observe 65521#u16 65521#u16 0#u32 0#u32

end DriverReportExtractCases

open DriverReportExtractCases
#guard ReportLeft == some []
#guard ReportAbsolute == some []

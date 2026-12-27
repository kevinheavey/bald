import OutputImageEdits

open Aeneas Aeneas.Std Result bald_output_image_edits
namespace DriverImageEditsCases

def observe (r : Result Bool) : Option Bool :=
  match r.match with
  | .ok b => some b
  | _ => none

def ImageEditsRecording := observe (ImageEdits.any ⟨true, false, false, false⟩)
def ImageEditsIndex := observe (ImageEdits.any ⟨false, false, true, false⟩)
def ImageEditsEndbr := observe (ImageEdits.any ⟨false, true, false, false⟩)
def ImageEditsBe8 := observe (ImageEdits.any ⟨false, false, false, true⟩)
def ImageEditsOutside := observe (ImageEdits.outside_code ⟨false, false, true, false⟩)

end DriverImageEditsCases

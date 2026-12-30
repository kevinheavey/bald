import FrameComes

/-! The facts about a link's inputs do not depend on the size of its `.eh_frame`. So an example without records for a PLT gives those facts for the same link with them. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
namespace FrameResized
variable {τ : Type} [Foreign τ] [Calls τ]

/-- The same link with a section of `n` bytes. -/
def resize (c : FragContext (σ := τ)) (n : Std.U64) : FragContext (σ := τ) := { c with layout := { c.layout with eh := { c.layout.eh with size := n } } }

variable {c : FragContext (σ := τ)} {n : Std.U64}

theorem opened {s : InputFrames (σ := τ)} (h : FrameWriter.Opened c s) : FrameWriter.Opened (resize c n) s := ⟨h.finds,h.sorted⟩

theorem here {E : Bool} {f : bald_layout_script_types.Frag} {s : InputFrames (σ := τ)} {raw : Slice Std.U8} {place : Std.U64} (h : FrameWriter.Here E c f s raw place) :
    FrameWriter.Here E (resize c n) f s raw place := by
  obtain ⟨a,b,o,d,e,f,g,h⟩ := h
  exact ⟨a,b,opened o,d,e,f,g,h⟩

theorem source {f : bald_layout_script_types.Frag} {p : FrameImage.Piece} (h : FrameWriteRun.Source c f p) : FrameWriteRun.Source (resize c n) f p := by
  cases h with
  | cie h kind long_ room quiet => exact .cie (c := resize c n) (here h) kind long_ room quiet
  | fde h kind owner reads known names quiet target after_ room short low start some_ is_ points bytes =>
    exact .fde (c := resize c n) (here h) kind owner reads known (fun k => ⟨(names k).kind,(names k).at_,(names k).known⟩) quiet target after_ room short low start some_ is_ points bytes

variable {cs : Case} {i : Nat} {s : InputFrames (σ := τ)}

theorem reaches {r : SystemLink.Frames.Record} (h : FrameOwn.Reaches cs c i s r) : FrameOwn.Reaches cs (resize c n) i s r := fun x m =>
  ⟨(h x m).1,fun k y hx hy => by
    obtain ⟨kind,value,addend,symbol,leads,relative,known⟩ := (h x m).2 k y hx hy
    exact ⟨kind,value,addend,symbol,leads,relative,known⟩⟩

theorem section_resized {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ] {src : Nat → bald_eh_frame.Source (σ := σ)}
    {id : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} {ps : List (FrameMixed.Part bald_eh_frame.CieKey)} (h : FrameComes.Section cs c src i id ps) :
    FrameComes.Section cs (resize c n) src i id ps := by
  obtain ⟨⟨s,all,pic,keeps,⟨a,b,d,e,f,g,h⟩,ids,records,tells,headers,kept⟩,bytes⟩ := h
  exact ⟨⟨s,all,pic,keeps,⟨opened a,b,d,e,f,g,h⟩,ids,records,tells,fun h m none_ => ⟨reaches (headers h m none_).1,(headers h m none_).2⟩,
    fun r mr h mh none_ own x subject kept_ => ⟨reaches (kept r mr h mh none_ own x subject kept_).1,(kept r mr h mh none_ own x subject kept_).2⟩⟩,bytes⟩

#print axioms section_resized
end FrameResized

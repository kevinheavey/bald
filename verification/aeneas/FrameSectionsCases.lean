import OutputApplyEh

/-! A file of 64 bytes, all 9. The records are 2 bytes into `.eh_frame`, which is at 6. They have 8 bytes, and the search table is at 24. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
namespace FrameSectionsCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

/-- A list as a slice. -/
def slice {T : Type} (l : List T) (h : l.length ≤ 128 := by decide) : Slice T := Slice.from l (by scalar_tac)

/-- The records get the byte 1 and have one row, the rows are sorted already, and the search table gets the byte 2. Each function goes where its type fits, since their
numbers change with the translation. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun _ _ _ _ rows _ => ok rows
    | exact fun _ _ _ out _ _ _ _ => do
        let out ← core.slice.Slice.fill core.clone.CloneU8 out 2#u8
        ok (.Ok (),out)
    | exact fun _ _ _ _ out => do
        let out ← core.slice.Slice.fill core.clone.CloneU8 out 1#u8
        ok (.Ok (alloc.vec.Vec.from [(0#u64,0#u64)] (by scalar_tac),.new _),out)
    | exact fun _ _ _ _ _ => ok (.Ok ⟨3#usize,Array.repeat 128#usize 7#u8,(5#u64,6#u64)⟩)
    | exact fun p cie _ => ok (.Ok (),.mk none p.offset p.section p.span p.code_offset p.bytes 20#u8 p.wide p.x64 p.big (cie.getD p.offset) p.fde p.phase p.mask p.bias)
    | exact fun _ _ => ok (Array.repeat 24#usize 1#u8)
    | exact fun _ _ => ok (.Ok (slice (List.replicate 32 1#u8)))
    | exact fun _ _ => ok (.Ok (.Full (slice [])))
    | exact fun _ _ => ok none
    | exact fun _ x => ok x
    | exact fun rows => match rows with | .Full s => ok (.Full ⟨s,0⟩) | .Compact s => ok (.Compact ⟨s,0⟩)
    | exact fun rows => ok (none,rows)
    | exact fun _ => ok ()
    | exact fun _ => ok false
    | exact fun _ => ok 0#usize
    | intros; exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

def frames : bald_layout_merge_types.OutputSection (σ := Unit) := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with offset := 6#u64, size := 10#u64 }
def head : bald_layout_merge_types.OutputSection (σ := Unit) := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with offset := 24#u64, size := 28#u64 }

/-- Two rows are reserved. -/
def layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Unit) :=
  { (by blank : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Unit)) with
    outsecs := slice [frames,head], sections := some { frame := 0#u32, header := some 1#u32 }
    eh := { (by blank : bald_layout_script_types.EhFrames (σ := Unit)) with base := 2#u64, size := 8#u64, fde_count := 2#usize } }

/-- How often the bytes of the file occur one after the other. -/
def runs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: l => match runs l with
    | (y,n) :: rest => if x = y then (y,n+1) :: rest else (x,1) :: (y,n) :: rest
    | [] => [(x,1)]

def FrameSectionsTail : Option (List (Nat × Nat)) :=
  match (write_eh_frame default () false { bytes := { ptr := slice (List.replicate 64 9#u8), len := 64#usize, borrow := () } } (slice []) layout).match with
  | .ok (.Ok (),out) => some (runs (out.bytes.ptr.val.map (·.val)))
  | _ => none
def FrameSectionsStart : Option (List (Nat × Nat)) := FrameSectionsTail
def FrameCompleteRoom : Option (List (Nat × Nat)) := FrameSectionsTail

/-- Of two rows for one address, the first stays. -/
def FrameKeepFirst : List (Nat × Nat) :=
  match (keep_first (.from [(1#u64,1#u64),(1#u64,2#u64),(2#u64,2#u64)] (by simp; scalar_tac))).match with
  | .ok rows => rows.val.map fun row => (row.1.val,row.2.val)
  | _ => []

/-- A record of four bytes for the PLT, at 3 in the file, and its row. -/
def FramePlanBytes : Option (List (Nat × Nat) × List (Nat × Nat)) :=
  let plan : bald_plt_unwind_types.Plan := .mk none 0#u64 0#u32 1#u64 0#u64 (Array.repeat 128#usize 0#u8) 4#u8 false true false 0#u64 0#u8 0#u8 0#u8 none
  match (bald_plt_unwind.write_plan { bytes := { ptr := slice (List.replicate 64 9#u8), len := 64#usize, borrow := () } } layout.eh frames layout.outsecs (.new _) plan).match with
  | .ok (.Ok (),out,rows) => some (runs (out.bytes.ptr.val.map (·.val)),rows.val.map fun row => (row.1.val,row.2.val))
  | _ => none
def FramePlanRow : Option (List (Nat × Nat) × List (Nat × Nat)) := FramePlanBytes

/-- Two sections with entries, behind one header of the inputs that both use. Each plan has 20 bytes. -/
def attach : Option (List Nat × List (Nat × Nat)) :=
  let file : bald_input_types.ObjectFile (σ := Unit) := by blank
  let eh : bald_layout_script_types.EhFrames (σ := Unit) :=
    { (by blank : bald_layout_script_types.EhFrames (σ := Unit)) with size := 104#u64, input := .Gnu, frags := (.from [⟨(),0#u32,24#u32,0#u64,.Cie 0#u32⟩] (by simp; scalar_tac) : alloc.vec.Vec _) }
  let plt : bald_layout_types.PltSections := { (by blank : bald_layout_types.PltSections) with code := 0#u32 }
  let run := fun eh => bald_plt_unwind.attach_one eh plt layout.outsecs (.X86_64,slice [file],⟨false,false⟩)
  match (do
    let (_,eh) ← run eh
    run eh).match with
  | .ok (.Ok (),eh) =>
    let list : List (Nat × Nat) := match eh.generated with
      | some (.mk (some q) at_ _ _ _ _ _ _ _ _ cie _ _ _ _) => [(at_.val,cie.val),(q.offset.val,q.cie.val)]
      | some (.mk none at_ _ _ _ _ _ _ _ _ cie _ _ _ _) => [(at_.val,cie.val)]
      | none => []
    some ([eh.size.val,eh.fde_count.val],list)
  | _ => none
def FrameAddedSize : Option (List Nat × List (Nat × Nat)) := attach
def FrameAddedNext : Option (List Nat × List (Nat × Nat)) := attach
def FrameAddedHeader : Option (List Nat × List (Nat × Nat)) := attach

/-- `.plt` and `.plt.sec`: the section and the header size of each plan, the last one first. -/
def FramePreparedLazy : Option (List (Nat × Nat)) :=
  let eh : bald_layout_script_types.EhFrames (σ := Unit) := { (by blank : bald_layout_script_types.EhFrames (σ := Unit)) with size := 104#u64, input := .Gnu }
  let di : bald_layout_types.DynInfo (σ := Unit) := by blank
  let plt : bald_layout_types.PltSections := { (by blank : bald_layout_types.PltSections) with lazy := some 0#u32, code := 1#u32 }
  let di := { di with layout := { di.layout with plt := .Entries plt } }
  match (bald_plt_unwind.prepare eh (some di) (slice []) layout.outsecs (.X86_64,⟨false,false⟩) false).match with
  | .ok (.Ok (),eh) => some (match eh.generated with
    | some (.mk (some q) _ code _ _ _ _ _ _ _ _ _ phase _ _) => [(code.val,phase.val),(q.section.val,q.phase.val)]
    | some (.mk none _ code _ _ _ _ _ _ _ _ _ phase _ _) => [(code.val,phase.val)]
    | none => [])
  | _ => none
def FramePreparedCode : Option (List (Nat × Nat)) := FramePreparedLazy

end FrameSectionsCases

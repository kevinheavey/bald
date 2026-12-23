import OutputBuild

/-! Schedule two files' copies into three output sections that the file stores in reverse. -/
open Aeneas Aeneas.Std Result bald_output_build
namespace JobScheduleCases

abbrev Table := Slice Std.U32

def zeros : Table := Slice.from [0#u32,0#u32,0#u32] (by scalar_tac)

/-- Sections 0, 1 and 2 at offsets 64, 63 and 62. -/
def offsets : core.ops.function.Fn Unit Std.U32 Std.U64 where
  FnMutInst := {
    FnOnceInst := { call_once := fun _ s => ok (place s) }
    call_mut := fun _ s => ok (place s,()) }
  call := fun _ s => ok (place s)
where place (s : Std.U32) : Std.U64 := if s = 0#u32 then 64#u64 else if s = 1#u32 then 63#u64 else 62#u64

def record : core.ops.function.FnMut (List (Nat × Nat)) (Std.Usize × StagedJob) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun seen x => ok ((),seen ++ [(x.1.val,x.2.shndx.val)])

/-- Section index, output section and size. -/
def stage (file : List (Std.Usize × Std.U32 × Std.U64)) : Result (alloc.vec.Vec StagedJob × Table) :=
  file.foldlM (fun (out,counts) (i,s,size) => stage_copy out counts i s 0#u64 size) (alloc.vec.Vec.new StagedJob,zeros)

def first := stage [(0#usize,0#u32,1#u64),(1#usize,2#u32,4#u64),(2#usize,0#u32,3#u64)]
def second := stage [(0#usize,1#u32,0#u64),(1#usize,2#u32,2#u64),(2#usize,0#u32,7#u64)]

def shown {α β : Type} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

def row (t : Table) := t.val.map (·.val)

/-- The counts of each file and of both. -/
def INIT16.counts := shown (do
  let (_,a) ← first
  let (_,b) ← second
  let t ← add_counts a b
  ok (a,b,t)) fun (a,b,t) => (row a,row b,row t)

/-- Where the second file starts, in one chunk with the first and in its own. -/
def starts (split : Bool) : Result (Table × Table) := do
  let (_,a) ← first
  let (_,b) ← second
  let base := Slice.from [2#u32,0#u32,0#u32] (by scalar_tac)
  if split then do
    let (one,base) ← chunk_start base a
    let (x,_) ← file_starts zeros one.slice a
    let (two,_) ← chunk_start base b
    let (y,_) ← file_starts zeros two.slice b
    ok (x,y)
  else do
    let t ← add_counts a b
    let (one,_) ← chunk_start base t
    let (x,rest) ← file_starts zeros one.slice a
    let (y,_) ← file_starts zeros rest b
    ok (x,y)

def INIT16.files := shown (starts false) fun (x,y) => (row x,row y)
def INIT16.chunk := shown (starts true) fun (x,y) => (row x,row y)

/-- Two sections with jobs, the later one stored first. -/
def INIT16.section := shown (lay_out (Slice.from [2#u32,0#u32] (by scalar_tac)) (Slice.from [3#u32,0#u32,2#u32] (by scalar_tac)) zeros)
  fun ((spans,total),base) => (spans.val.map fun s : bald_output_apply_types.JobSpan => (s.output_section.val,s.start.val,s.len.val),total.val,row base)

/-- The sections with jobs, in file order. -/
def INIT16.order := shown (section_spans offsets (Slice.from [3#u32,0#u32,2#u32] (by scalar_tac)) ())
  fun (spans,_,total) => (spans.val.map fun s : bald_output_apply_types.JobSpan => s.output_section.val,total.val)

/-- Copies of no bytes are left out. -/
def INIT16.empty := shown second fun (list,_) => list.val.map fun j : StagedJob => j.shndx.val

/-- The cursors after the first file's copies. -/
def INIT16 := shown (do
  let (list,_) ← first
  scatter_file record list.slice (Slice.from [2#u32,0#u32,0#u32] (by scalar_tac)) []) row

end JobScheduleCases

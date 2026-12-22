import LinkDecisionLoop
import PatchPolicy.Funs

/-! Interpret the three coordinates in the actual gap type. No
offset or length is truncated when building the bounded vector. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result Relr.Store PatchPolicy.bald_input_patch_spans

abbrev Vector := alloc.vec.Vec GapCopy

def index (n : Nat) : Std.Usize :=
  if h : n ≤ Std.Usize.max then Std.Usize.ofNatCore n (by scalar_tac) else 0#usize

theorem value {n} (h : n ≤ Std.Usize.max) : (index n).val = n := by
  simp only [index,h,↓reduceDIte]
  scalar_tac

def entry (r : Window) : GapCopy := ⟨index r.start,index r.stop,index r.start⟩

def request (j : Job) (g : GapCopy) : Write :=
  ⟨j.base+g.output_start.val,
    ((octets j.input).drop g.input_start.val).take (g.input_end.val-g.input_start.val)⟩

def vector (rs : List Window) (h : rs.length ≤ Std.Usize.max) : Vector :=
  alloc.vec.Vec.from (rs.map entry) (by simpa)

def pack (rs : List Window) : Result (Option Vector) :=
  if h : rs.length ≤ Std.Usize.max then ok (some (vector rs h)) else fail .panic

theorem unpack {j : Job} {rs : List Window} (bounded : inside j rs) {small} :
    (vector rs small).val.map (request j) = rs.map (write j) := by
  simp only [vector,alloc.vec.Vec.val,alloc.vec.Vec.from,Slice.from_val]
  rw [List.map_map]
  apply List.map_congr_left
  intro r mem
  have h := bounded r mem
  have lim : j.size ≤ Std.Usize.max := by
    simp [Job.size,octets]
  simp only [Function.comp_apply,entry,request,write,value (show r.start ≤ Std.Usize.max by omega),
    value (show r.stop ≤ Std.Usize.max by omega)]

theorem empty {rs : List Window} {h} :
    alloc.vec.Vec.is_empty (vector rs h) = ok rs.isEmpty := by
  simp only [vector,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,alloc.vec.Vec.val,alloc.vec.Vec.from,
    Slice.from_val,List.length_map]
  cases rs <;> rfl

def choice (j : Job) : PatchPolicy.bald_input_patch_compare.Comparison → Decision.Choice
  | .Unchanged => .unchanged
  | .Changed => .window
  | .Gaps v => .gaps (v.val.map (request j))

end LinkPatch.Scan

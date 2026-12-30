import WasmPlaceWalk
import WasmPlaceBlock

/-! Two output segments of two files, for which the assumptions about addresses hold together: data, and then thread-locals. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image Thing Walk)
namespace WasmBlockExample
open WasmPlace

/-- Each file has a segment of data and one of thread-locals. The second file's have twice the alignment and the size of the first's. -/
def file (align : Nat) (bytes : ByteArray) : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {data := #[⟨.passive,bytes⟩,⟨.passive,bytes⟩]}, segments := #[⟨".data",align,0⟩,⟨".tdata",align,2⟩], data := #[#[],#[]]}

def link : Link where
  options := {shared := true}
  files := #[file 2 ⟨#[1,2,3,4]⟩,file 3 ⟨#[1,2,3,4,5,6,7,8]⟩]
  listed := [0,1]
  direct := [0,1]
  groups := {}
  chosen := {}

def image : Image where
  place := ((((({} : Std.HashMap Thing Nat).insert (.data 0 0 0) 1024).insert (.data 1 0 0) 1032).insert (.data 0 1 0) 1040).insert (.data 1 1 0) 1048)
  threadBase := 1040
  threadSize := 16
  threadAlign := 8

theorem at_ (t : Thing) : image.at t = if t = .data 1 1 0 then some 1048 else if t = .data 0 1 0 then some 1040 else if t = .data 1 0 0 then some 1032 else
    if t = .data 0 0 0 then some 1024 else none := by
  unfold image Image.at
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := t)]

/-- What layout looks at. -/
def rules : Rules Key where
  align k := if k.1 = 0#usize then 2 else 3
  size k := if k.1 = 0#usize then 4 else 8
  pool? _ := none
  length _ := 0

def data : List Key := [(0#usize,0#usize),(1#usize,0#usize),(0#usize,1#usize),(1#usize,1#usize)]
def starts : List Nat := [0,2,4]
def addresses : List Nat := [1024,1032,1040,1048]

theorem runs : Runs rules (fun _ => false) data starts addresses := by
  refine ⟨fun _ => ⟨1024,1040,?_⟩,fun _ => ⟨1040,1056,?_⟩,trivial⟩
  · exact .cons (by unfold Least; decide +kernel) (.cons (by unfold Least; decide +kernel) .nil)
  · exact .cons (by unfold Least; decide +kernel) (.cons (by unfold Least; decide +kernel) .nil)

/-- **The data is a run of the claim**, with a gap for the second file's alignment. -/
theorem walked : Walk link image 1024 [(0,0),(1,0)] 1040 := by
  obtain ⟨n,e,run⟩ := runs.run (s := 0) (k := 0) (a := 0) (b := 2) rfl (by decide) rfl rfl (by simp)
  have stand : Stand link image [(0,0),(1,0)] (((data.drop 0).take (2-0)).map fun k => (2^rules.align k,rules.size k)) ((addresses.drop (0-0)).take (2-0)) :=
    .cons ⟨_,_,_,rfl,rfl,by simp [at_]⟩ (.cons ⟨_,_,_,rfl,rfl,by simp [at_]⟩ .nil)
  exact run.walk stand (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def threaded (k : Key) : Bool := k.2 = 1#usize

theorem threads : Threads rules threaded data starts addresses none (some (1040,1056,3)) := by
  refine ⟨1024,1040,3,⟨by decide +kernel,by decide +kernel,?_⟩,1040,1056,3,⟨by decide +kernel,by decide +kernel,?_⟩,rfl⟩
  all_goals
    intro i k x hk hx _
    match i with
    | 0 => cases hk; cases hx; decide +kernel
    | 1 => cases hk; cases hx; decide +kernel
    | _+2 => cases hk

/-- **The second file's thread-local is in the block**, and aligned in each thread's copy. -/
theorem block : 1040 ≤ 1048 ∧ 1048+8 ≤ 1040+16 ∧ (link.options.shared = true →
    image.threadAlign = 2^image.threadAlign.log2 ∧ ∀ a, link.alignment? (.data 1 1 0) = some a → image.threadBase % a = 0 ∧ image.threadAlign % a = 0) := by
  obtain ⟨s,e,al,is,spot⟩ := threads.spot (c := 0) (k := 1) (a := 2) (b := 4) rfl (by decide) rfl rfl (by decide +kernel) (by
    intro j a b ha hb own
    match j with
    | 0 => cases ha; cases hb; revert own; decide +kernel
    | 1 => rfl
    | _+2 => cases hb)
  cases is
  refine block_ok (l := link) (im := image) spot rfl ?_ (.data 1 1 0) 1048 ⟨some (.data 1 1 0),1048,8,false⟩ (by simp [at_]) (by decide +kernel) rfl
  intro f s p n x h own span
  rw [at_] at h
  split at h
  · next z => cases z; cases h; cases span; exact ⟨1,_,_,rfl,rfl,rfl,by decide +kernel⟩
  split at h
  · next z => cases z; cases h; cases span; exact ⟨0,_,_,rfl,rfl,rfl,by decide +kernel⟩
  split at h
  · next z => cases z; exact absurd own (by decide +kernel)
  split at h
  · next z => cases z; exact absurd own (by decide +kernel)
  · cases h

#print axioms walked
#print axioms block
end WasmBlockExample

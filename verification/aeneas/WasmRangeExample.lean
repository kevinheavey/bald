import WasmRangeNamed

/-! Two files with counters and read-only data, for which the assumptions about the ends of sections hold together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_values
open WasmLink.Meaning (Link Image Thing)
open WasmCustomNames (Named literal_utf8)
namespace WasmRangeExample
open WasmRange
set_option linter.unusedSimpArgs false

def items (T : Type) : core.iter.traits.iterator.Iterator (List T) T := { next := fun rest => ok (rest.head?, rest.tail) }
theorem list_yields {T : Type} : ∀ l : List T, (items T).Yields l l
  | [] => .nil (t := []) rfl
  | _ :: l => .cons (t := l) rfl (list_yields l)

def counters : Str := toStr "counters"
def rodata : Str := toStr ".rodata"
theorem named_ : Named "counters" counters := by unfold Named counters; rw [literal_utf8]; decide +kernel
theorem named' : Named ".rodata" rodata := by unfold Named rodata; rw [literal_utf8]; decide +kernel

/-- The segments, by their files and places there. The second file's counters follow the first's. -/
def rows : List Row := [(counters,false,(0#usize,0#usize)),(rodata,false,(0#usize,1#usize)),(counters,false,(1#usize,0#usize))]
def places (k : Key) : Range := if k = (0#usize,0#usize) then (1040#u64,1044#u64) else if k = (0#usize,1#usize) then (1024#u64,1027#u64) else (1044#u64,1052#u64)
def spans : core.ops.function.Fn Unit Key Range := ⟨⟨⟨fun _ k => ok (places k)⟩,fun _ k => ok (places k,())⟩,fun _ k => ok (places k)⟩
def at_ (k : Key) : Nat × Nat := ((places k).1.val,(places k).2.val)

theorem counted : sectionOf counters false = some counters := (same_section named_ named_ (by decide) (by decide +kernel)).mpr ⟨rfl,rfl⟩
theorem read : sectionOf rodata false = some (toStr "") := (read_only named').mpr (by decide +kernel)
theorem other : counters ≠ toStr "" := by
  intro h
  have := congrArg (·.val.length) h
  revert this
  decide +kernel

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

theorem ran : ∃ v, range.ranges (items _) (items _) spans [counters,toStr ""] rows () = ok v ∧
    look v counters = some (some (1040#u64,1052#u64)) ∧ look v (toStr "") = some (some (1024#u64,1027#u64)) := by
  obtain ⟨_,p1⟩ := insert_ok [] counters none
  obtain ⟨_,p2⟩ := insert_ok [(counters,none)] (toStr "") none
  obtain ⟨_,p3⟩ := insert_ok [(toStr "",none),(counters,none)] counters (some (1040#u64,1044#u64))
  obtain ⟨_,p4⟩ := insert_ok [(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)] (toStr "") (some (1024#u64,1027#u64))
  obtain ⟨_,p5⟩ := insert_ok [(toStr "",some (1024#u64,1027#u64)),(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)] counters (some (1040#u64,1052#u64))
  refine ⟨[(counters,some (1040#u64,1052#u64)),(toStr "",some (1024#u64,1027#u64)),(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)],?_,?_,?_⟩
  · unfold range.ranges range.ranges_loop0 range.ranges_loop1
    simp only [hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
    have first : loop (fun (iter1,ranges1) => range.ranges_loop0.body (items Str) iter1 ranges1) ([counters,toStr ""],[]) = ok [(toStr "",none),(counters,none)] :=
      go (y := ([toStr ""],[(counters,none)])) (by simp [range.ranges_loop0.body,items,p1])
        (go (y := ([],[(toStr "",none),(counters,none)])) (by simp [range.ranges_loop0.body,items,p2]) (fin (by simp [range.ranges_loop0.body,items])))
    rw [first]
    simp only [bind_ok]
    refine go (y := (rows.tail,[(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)])) ?_
      (go (y := (rows.tail.tail,[(toStr "",some (1024#u64,1027#u64)),(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)])) ?_
        (go (y := ([],[(counters,some (1040#u64,1052#u64)),(toStr "",some (1024#u64,1027#u64)),(counters,some (1040#u64,1044#u64)),(toStr "",none),(counters,none)])) ?_ (fin ?_)))
    · simp [range.ranges_loop1.body,items,rows,section_ok,counted,get_ok,look,other,spans,places,range.around,p3]
    · simp [range.ranges_loop1.body,items,rows,section_ok,read,get_ok,look,Ne.symm other,spans,places,range.around,p4]
    · simp [range.ranges_loop1.body,items,rows,section_ok,counted,get_ok,look,other,spans,places,range.around,p5]
    · simp [range.ranges_loop1.body,items]
  · simp [look]
  · simp [look,Ne.symm other]

/-! ## The link -/

def file (segments : List (String × ByteArray)) : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {data := (segments.map fun x => ⟨.passive,x.2⟩).toArray}, segments := (segments.map fun x => ⟨x.1,2,0⟩).toArray, data := (segments.map fun _ => #[]).toArray}

def link : Link where
  options := default
  files := #[file [("counters",⟨#[1,0,0,0]⟩),(".rodata",⟨#[7,8,9]⟩)],file [("counters",⟨#[2,0,0,0,3,0,0,0]⟩)]]
  listed := [0,1]
  direct := [0,1]
  groups := {}
  chosen := {}

def image : Image where
  place := ((({} : Std.HashMap Thing Nat).insert (.data 0 1 0) 1024).insert (.data 0 0 0) 1040).insert (.data 1 0 0) 1044

theorem image_at (t : Thing) : image.at t = if t = .data 1 0 0 then some 1044 else if t = .data 0 0 0 then some 1040 else if t = .data 0 1 0 then some 1024 else none := by
  unfold image Image.at
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := t)]

theorem placed : Placed link image rows at_ := by
  intro f s p n x info bytes fixups h span seg
  rw [image_at] at h
  split at h
  · next z => cases z; cases h; cases span; cases seg; exact ⟨(counters,false,(1#usize,0#usize)),by simp [rows],named_,by decide +kernel,by decide +kernel⟩
  split at h
  · next z => cases z; cases h; cases span; cases seg; exact ⟨(counters,false,(0#usize,0#usize)),by simp [rows],named_,by decide +kernel,by decide +kernel⟩
  split at h
  · next z => cases z; cases h; cases span; cases seg; exact ⟨(rodata,false,(0#usize,1#usize)),by simp [rows],named',by decide +kernel,by decide +kernel⟩
  · cases h

/-- **The bounds of both sections**, as Bald finds them: they are around the segments of the claim, and the counters end where the second file's do. -/
theorem bounds : ∃ v, range.ranges (items _) (items _) spans [counters,toStr ""] rows () = ok v ∧ Gives v counters 0#u64 true 1040 ∧ Gives v counters 0#u64 false 1052 ∧
    1040 ≤ 1044 ∧ 1044+8 ≤ 1052 ∧ (∃ s ∈ spansOf at_ counters rows, s.2 = 1052) ∧ ∀ n, Gives v (toStr "") 0#u64 false n → 1024+3 ≤ n := by
  obtain ⟨v,run,here,here'⟩ := ran
  have exact_ := ranges_exact (list_yields _) (list_yields _) (at_ := at_) (fun k r h => by
    have : places k = r := by simpa [spans] using h
    subst this; rfl) run
  have start : Gives v counters 0#u64 true 1040 := ⟨_,1040#u64,here,by simp [range.bound],rfl⟩
  have stop : Gives v counters 0#u64 false 1052 := ⟨_,1052#u64,here,by simp [range.bound],rfl⟩
  have right (q : Str) (m : q ∈ [counters,toStr ""]) : ∀ r, look v q = some r → Around r (spansOf at_ q rows) := by
    intro r h
    obtain ⟨r',h',around⟩ := exact_ q m
    cases h.symm.trans h'
    exact around
  have within := bounds_within placed named_ (by decide) (by decide +kernel) (right counters (by simp)) start stop (1,0) (by decide +kernel) 0 1044 ⟨some (.data 1 0 0),1044,8,false⟩ (by simp [image_at]) rfl
  refine ⟨v,run,start,stop,within.1,within.2,?_,?_⟩
  · rcases bounds_ends (right counters (by simp)) start stop with ⟨none_,_⟩ | ⟨_,_,_,last⟩
    · exact absurd none_ (by decide +kernel)
    · exact last
  · exact (read_only_ok placed (right (toStr "") (by simp)) (t := .data 0 1 0) (a := 1024) (x := ⟨some (.data 0 1 0),1024,3,false⟩) (by simp [image_at]) (by decide +kernel) rfl).2

#print axioms ran
#print axioms bounds
end WasmRangeExample

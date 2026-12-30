import WasmSegmentPieces
import WasmDataWritten
import WasmLinkStartedExample

/-! Two files' data in one module, for which the assumptions of the proofs about segments hold together. Two inputs become one segment with a gap between
them, then come thread-locals, with a template and without, and zeros. `WasmLinkStartedExample` has the module that fills its shared memory with these. -/
open Aeneas Aeneas.Std Result bald_wasm_image_data
open WasmSegment WasmSegmentNumber WasmSegmentPieces WasmDataPlaced
open WasmLink.Meaning (Link Image Thing)
namespace WasmPiecesExample
set_option linter.unusedSimpArgs false

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val _ _

def bytes_ (l : List Std.U8) (h : l.length ≤ Std.Usize.max := by small) : Bytes := .Owned (vec l h)
theorem text_ (l : List Std.U8) (h) : text (bytes_ l h) = l := vec_val _ _

def a : Entry := (toStr ".rodata",1024#u64,bytes_ [1#u8,2#u8],false,false)
def b : Entry := (toStr ".rodata",1028#u64,bytes_ [3#u8],false,false)
def c : Entry := (toStr ".tdata",1032#u64,bytes_ [4#u8,0#u8,0#u8,0#u8],true,false)
def d : Entry := (toStr ".tbss",1036#u64,bytes_ [0#u8,0#u8,0#u8,0#u8],true,true)
def e : Entry := (toStr ".bss",1040#u64,bytes_ [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8],false,true)
def inputs : List Entry := [a,b,c,d,e]

def segment (n : String) (index : Option Std.U32) (address : Std.U64) (size : Std.U32) (tls : Bool) (l : List Std.U8) (h : l.length ≤ Std.Usize.max := by small) : Out :=
  ⟨n,⟨index,address,size,tls⟩,bytes_ l h⟩

def ab := segment ".rodata" (some 0#u32) 1024#u64 5#u32 false [1#u8,2#u8,0#u8,0#u8,3#u8]
def c' := segment ".tdata" (some 0#u32) 1032#u64 4#u32 true [4#u8,0#u8,0#u8,0#u8]
def d' := segment ".tbss" none 1036#u64 4#u32 true []
def e' := segment ".bss" none 1040#u64 8#u32 false []
def segments_ : List Out := [ab,c',d',e']

theorem chunks : inputs.map Entry.chunk = [(1024,[1#u8,2#u8]),(1028,[3#u8]),(1032,[4#u8,0#u8,0#u8,0#u8]),(1036,List.replicate 4 0#u8),(1040,List.replicate 8 0#u8)] := by
  simp [inputs,Entry.chunk,a,b,c,d,e,text_,List.replicate]

theorem chunks' : segments_.map chunk = [(1024,[1#u8,2#u8,0#u8,0#u8,3#u8]),(1032,[4#u8,0#u8,0#u8,0#u8]),(1036,List.replicate 4 0#u8),(1040,List.replicate 8 0#u8)] := by
  simp [segments_,segment,chunk,ab,c',d',e',text_,List.replicate]

theorem read_same (n : Nat) : reads (segments_.map chunk) n = reads (inputs.map Entry.chunk) n := by
  rw [chunks,chunks']
  by_cases low : n < 1024
  · simp [reads,Chunk.byte?,show ¬ 1024 ≤ n by omega,show ¬ 1028 ≤ n by omega,show ¬ 1032 ≤ n by omega,show ¬ 1036 ≤ n by omega,show ¬ 1040 ≤ n by omega]
  by_cases high : 1048 ≤ n
  · have none_ (c : Chunk) (h : c.stop ≤ 1048) : c.byte? n = none := Chunk.byte_none (.inr (Nat.le_trans h high))
    simp only [reads,List.findSome?_cons,List.findSome?_nil]
    repeat rw [none_ _ (by decide)]
  · interval_cases n <;> decide +kernel

theorem joined : Joined inputs segments_ where
  sized := by
    intro o m
    simp only [segments_,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> constructor <;> simp [ab,c',d',e',segment,text_]
  apart := by decide +kernel
  reads := read_same
  stop := by
    intro n all o m
    simp only [segments_,List.mem_cons,List.not_mem_nil,or_false] at m
    have hb := all b (by simp [inputs])
    have hc := all c (by simp [inputs])
    have hd := all d (by simp [inputs])
    have he := all e (by simp [inputs])
    rcases m with rfl | rfl | rfl | rfl
    · exact hb
    · exact hc
    · exact hd
    · exact he
  covers := by
    intro x m
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ab,by simp [segments_],by decide +kernel⟩
    · exact ⟨ab,by simp [segments_],by decide +kernel⟩
    · exact ⟨c',by simp [segments_],by decide +kernel⟩
    · exact ⟨d',by simp [segments_],by decide +kernel⟩
    · exact ⟨e',by simp [segments_],by decide +kernel⟩
  runs := by
    refine ⟨[[a,b],[c],[d],[e]],rfl,.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))⟩
    all_goals exact ⟨by decide +kernel,⟨_,rfl,by decide +kernel⟩,⟨_,rfl,by decide +kernel⟩⟩

theorem order : inputs.Pairwise Before := by decide +kernel

theorem blocked : Blocked inputs 1032 8 where
  inside := by decide +kernel
  outside := by decide +kernel
  some_ := .inl ⟨c,by simp [inputs],rfl,.inr (by decide +kernel)⟩

theorem numbered : Numbered false 0 segments_ [ab,renumber c' 1#u32,d',e'] 2 :=
  .take (k := 0#u32) rfl rfl (.take rfl rfl (.skip rfl (.skip rfl .nil)))

/-! ## Shared memory -/

theorem pieces_ : [ab,renumber c' 1#u32,d',e'].map piece = WasmLink.Meaning.StartedExample.pieces := by
  simp [piece,ab,c',d',e',segment,renumber,WasmLink.Meaning.StartedExample.pieces]

theorem laid : WasmLink.Meaning.Laid WasmLink.Meaning.StartedExample.out WasmLink.Meaning.StartedExample.block WasmLink.Meaning.StartedExample.pieces :=
  pieces_ ▸ laid_ok (b := WasmLink.Meaning.StartedExample.block) joined order blocked numbered (by decide +kernel) WasmLink.Meaning.StartedExample.laid.passive

/-- The template of the thread-locals can be filled in. -/
theorem filled : (⟨some 1,1032,4,true⟩ : WasmLink.Meaning.Chunk).Good WasmLink.Meaning.StartedExample.out false [] := by
  have all := filled_ok (out := WasmLink.Meaning.StartedExample.out) (wide := false) (first := []) joined numbered rfl (by decide +kernel) (by decide +kernel)
  rw [pieces_] at all
  exact all _ (by simp [WasmLink.Meaning.StartedExample.pieces])

theorem each_covered {x : Entry} (m : x ∈ inputs) : Covered WasmLink.Meaning.StartedExample.out x.chunk.1 x.chunk.stop :=
  shared_covers joined (by
    intro o m
    simp only [segments_,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> decide +kernel) WasmLink.Meaning.StartedExample.fills m

/-- The second file's read-only data, and thread-locals that no segment has. -/
theorem covered : Covered WasmLink.Meaning.StartedExample.out 1028 1029 ∧ Covered WasmLink.Meaning.StartedExample.out 1036 1040 :=
  ⟨each_covered (x := b) (by simp [inputs]),each_covered (x := d) (by simp [inputs])⟩

/-! ## The data of the link -/

/-- The files, with the bytes that their segments have here. -/
def file (names : List (String × ByteArray)) : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {data := (names.map fun x => ⟨.passive,x.2⟩).toArray}, segments := (names.map fun x => ⟨x.1,0,0⟩).toArray, data := (names.map fun _ => #[]).toArray}

def link : Link where
  options := {shared := true}
  files := #[file [(".rodata",⟨#[1,2]⟩),(".tdata",⟨#[4,0,0,0]⟩)],file [(".rodata",⟨#[3]⟩),(".bss",⟨#[0,0,0,0,0,0,0,0]⟩)]]
  listed := [0,1]
  direct := [0,1]
  groups := {}
  chosen := {}

def image : Image where
  place := ((((({} : Std.HashMap Thing Nat).insert (.data 0 0 0) 1024).insert (.data 1 0 0) 1028).insert (.data 0 1 0) 1032).insert (.data 1 1 0) 1040).insert
    (.made "__heap_base") 1056

theorem at_ (t : Thing) : image.at t = if t = .made "__heap_base" then some 1056 else if t = .data 1 1 0 then some 1040 else if t = .data 0 1 0 then some 1032 else
    if t = .data 1 0 0 then some 1028 else if t = .data 0 0 0 then some 1024 else none := by
  unfold image Image.at
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := t)]

/-- The second file's zeros, as `Begins.written` asks. -/
theorem written : ∃ w ∈ WasmLink.Meaning.writes WasmLink.Meaning.StartedExample.out, w.start ≤ 1040 ∧ 1048 ≤ w.start+w.size := by
  refine (written_ok (l := link) (im := image) (fun t n x h own span => .inr ?_) (.data 1 1 0) 1040 ⟨some (.data 1 1 0),1040,8,false⟩ (by simp [at_]) rfl rfl).resolve_left nofun
  have inside {y : Entry} (m : y ∈ inputs) (low : y.chunk.1 ≤ x.start) (high : x.start+x.size ≤ y.chunk.stop) :
      ∃ a b, a ≤ x.start ∧ x.start+x.size ≤ b ∧ Covered WasmLink.Meaning.StartedExample.out a b := ⟨_,_,low,high,each_covered m⟩
  rw [at_] at h
  split at h
  · next e => subst e; cases own
  split at h
  · next z => subst z; cases h; cases span; exact inside (y := e) (by simp [inputs]) (by decide +kernel) (by decide +kernel)
  split at h
  · next z => subst z; cases h; cases span; exact inside (y := c) (by simp [inputs]) (by decide +kernel) (by decide +kernel)
  split at h
  · next z => subst z; cases h; cases span; exact inside (y := b) (by simp [inputs]) (by decide +kernel) (by decide +kernel)
  split at h
  · next z => subst z; cases h; cases span; exact inside (y := a) (by simp [inputs]) (by decide +kernel) (by decide +kernel)
  · cases h

/-! ## A module with fixed addresses -/

def rows : List WasmData.Piece := [(some 1024#u64,(vec [1#u8,2#u8,0#u8,0#u8,3#u8]).slice),(some 1032#u64,(vec [4#u8,0#u8,0#u8,0#u8]).slice)]

theorem fixed : Covered {data := (rows.map (data false)).toArray} 1032 1036 := by
  refine static_covers joined (ps := rows) (wide := false) (e := c) ?_ rfl ?_ (by simp [inputs]) rfl
  · intro p m
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨by decide +kernel,fun _ a h => by cases h; decide +kernel⟩
  · have full : (segments_.filter (·.runtime.index.isSome)).map chunk = [(1024,[1#u8,2#u8,0#u8,0#u8,3#u8]),(1032,[4#u8,0#u8,0#u8,0#u8])] := by
      simp [segments_,segment,chunk,ab,c',d',e',text_]
    rw [full]
    simp [rows]
    exact ⟨vec_val _ _,vec_val _ _⟩

#print axioms laid
#print axioms filled
#print axioms covered
#print axioms written
#print axioms fixed
end WasmPiecesExample

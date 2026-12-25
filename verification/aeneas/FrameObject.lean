import FrameCollected

/-! An object file for the examples of links that meet the hypotheses about the unwind stage, and what the reference reads from it. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
namespace FrameObject

/-- A 64-bit x86-64 object: 16 bytes of code in section 1, `.eh_frame` with a header and a frame description for them in section 2,
and its relocation. `readelf` shows both records. -/
def object_ : ByteArray := ⟨#[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,0,0,0,0,0,0,
  0,0,0,0,0,64,0,0,0,0,0,64,0,7,0,6,0,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,195,20,0,0,0,0,
  0,0,0,1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,32,0,
  0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,116,101,120,116,0,46,114,101,108,97,46,101,104,95,102,114,97,
  109,101,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,
  0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,12,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,
  0,0,0,0,0,0,24,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,22,0,0,0,2,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,152,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,5,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,
  0,0,0,0,30,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,200,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,201,0,0,0,0,0,
  0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

/-- The same bytes for the translated code. -/
def file : List Std.U8 := object_.data.toList.map fun b => ⟨b.toBitVec⟩

theorem same : LinkBytes.bytes file = object_ := by
  have raw_ : (LinkBytes.raw ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := by funext b; rfl
  unfold LinkBytes.bytes file
  rw [List.map_map,raw_,List.map_id]
  refine ByteArray.ext ?_
  rw [List.data_toByteArray]

def info : FileInfo := match readInfoAs 8 1 object_ with
  | .ok f => f
  | .error _ => ⟨#[],0,#[]⟩

def text : Section := ⟨2,1,2,80,48,0,0,0⟩

/-- The reference's record of the function. -/
def record : Frames.Record := ⟨1,0,16,[0,0,0,0,0,0,0,0]⟩

/-- The link keeps the function, and puts it at 0x1000. -/
def kept (code : Nat) : Bool := code == 1
def places : LinkPlan.Layout := [⟨1,0x1000,0⟩]

set_option maxRecDepth 100000 in
theorem reads : readInfoAs 8 1 object_ = .ok info := by
  have yes : (match readInfoAs 8 1 object_ with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold info
  cases h : readInfoAs 8 1 object_ with
  | error e => rw [h] at yes; cases yes
  | ok f => rfl

/-- The reference takes the file, and reads the function's record from its unwind section. -/
theorem taken : ∃ i ps a p, decodeWith [object_] [] {} .runtime = .ok (i,ps,a) ∧ p ∈ ps ∧ p.block.unwind = true ∧ p.block.id = 2 ∧ FrameReads.Gave [object_] p [record] := by
  have yes : (match decodeWith [object_] [] {} .runtime with
      | .ok (_,ps,_) => ps.any (fun p => p.block.unwind && p.block.id == 2 && match Frames.read [object_] { p with labels := [] } with
        | .ok rs => rs.map (fun r => (r.code,r.addend,r.len,r.instructions)) == [(1,0,16,[0,0,0,0,0,0,0,0])]
        | .error _ => false)
      | .error _ => false) = true := by decide +kernel
  cases h : decodeWith [object_] [] {} .runtime with
  | error e => rw [h] at yes; cases yes
  | ok x =>
    obtain ⟨i,ps,a⟩ := x
    rw [h] at yes
    obtain ⟨p,mem,is⟩ := List.any_eq_true.mp yes
    simp only [Bool.and_eq_true,beq_iff_eq] at is
    refine ⟨i,ps,a,p,rfl,mem,is.1.1,is.1.2,.inl ?_⟩
    cases got : Frames.read [object_] { p with labels := [] } with
    | error e => rw [got] at is; cases is.2
    | ok rs =>
      rw [got] at is
      have fields := eq_of_beq is.2
      match rs with
      | [] => simp at fields
      | [⟨a,b,c,d⟩] =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at fields
        obtain ⟨rfl,rfl,rfl,rfl⟩ := fields
        rfl
      | _ :: _ :: _ => simp at fields

theorem section_ : info.sections[2]? = some text := by
  have is : (info.sections[2]?.map fun s => [s.index,s.kind,s.flags,s.start,s.size,s.link,s.info,s.stride]) = some [2,1,2,80,48,0,0,0] := by decide +kernel
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,here,fields⟩ := Option.map_eq_some_iff.mp is
  cases fields
  exact here
theorem offsets : rowOffsets info text = [128] := by decide +kernel
theorem valid : Cfi.valid object_ info text [128] = true := by decide +kernel
theorem symbols : (info.symbols.map fun s => (s.info,s.value,s.sect)) = #[(0,0,0),(3,0,1)] := by decide +kernel
theorem words : (number object_ 128 8,number object_ 136 4,number object_ 140 4,number object_ 144 8,number object_ 116 4) = (32,2,1,0,16) := by decide +kernel
theorem ends : Cfi.stop object_ text 24 = 48 := by decide +kernel
theorem code : Relr.Store.read (bytes object_) 120 8 = [0,0,0,0,0,0,0,0] := by decide +kernel

theorem symbol {n : Nat} {y : Objects.Symbol} (at_ : info.symbols[n]? = some y) (is : y.info = 3) : n = 1 ∧ y.value = 0 ∧ y.sect = 1 := by
  have row : (info.symbols.map fun s => (s.info,s.value,s.sect))[n]? = some (y.info,y.value,y.sect) := by rw [Array.getElem?_map,at_]; rfl
  rw [symbols,is] at row
  match n with
  | 0 => simp at row
  | 1 => simp only [List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at row; exact ⟨rfl,row.2.1.symm,row.2.2.symm⟩
  | n+2 => simp at row

#print axioms taken
end FrameObject

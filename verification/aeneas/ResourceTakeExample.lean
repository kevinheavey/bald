import ResourceTake
import ResourceRowCases

/-! `data_right` for an object as windres makes it: one section with the tree of `ResourceRowCases` and then the data, two bytes at 96. The symbol is that of the
section. `#guard` runs Bald's function. -/
open Aeneas Aeneas.Std Result bald_pe_resources_read
open PeLink PeLink.Meaning PeLink.Link PeLink.Meaning.Collected Relr
namespace ResourceTakeExample

def file : ByteArray := ⟨((ResourceRowCases.tree1.map fun n : Nat => n.toUInt8) ++ [0,0,0,0,7,8]).toArray⟩
def entry : Fixup := ⟨72,3,0,0⟩
def part : PeLink.Section := { (default : PeLink.Section) with «name» := ".rsrc", flags := 0x40000040, align := some 4, size := 98, data := file, fixups := #[entry] }
def input : ObjectFile := { (default : ObjectFile) with path := "resources.o", machine := some .x64, sections := #[part], symbols := #[⟨".rsrc",.inside 0,0,3,false,none⟩] }
def link : Meaning.Link := ⟨{ job := { Style.gnu.job with machine := some .x64 } },none,{ files := #[.object { (default : ObjectFile) with path := "own" },.object input] }⟩

private theorem parts_are : parts input = [(part,0)] := by
  simp [parts,input,part]
private theorem filled_is : filled part = file := by
  apply ByteArray.ext; simp [filled,part,show file.size = 98 from by decide +kernel]
def starts : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
private theorem begins : starts[0]? = some 0 := by simp [starts]
def memory : PeLink.Memory := ⟨file,.x64,0,98,#[⟨"",0,98,0,98,true,false,false⟩],#[],false,{}⟩
private theorem size : file.size = 98 := by decide +kernel
private theorem usual : Usual part := ⟨Nat.le_of_eq size,by
    intro q mem
    obtain rfl : q = entry := by simpa [part] using mem
    decide,by simp [part]⟩
private theorem word : Elf.number file 72 4 = 96 := by decide +kernel
theorem stands : Collected.Memory link input starts memory := by
  refine ⟨rfl,size,?_,?_,?_,?_⟩
  · rw [parts_are]; intro p mem
    obtain rfl : p = (part,0) := by simpa using mem
    exact ⟨0,begins,by decide⟩
  · rw [parts_are]; intro p mem
    obtain rfl : p = (part,0) := by simpa using mem
    refine ⟨file,⟨size,fun i _ => by rw [filled_is],fun q mem => ?_⟩,fun a ha i _ => ?_⟩
    · obtain rfl : q = entry := by simpa [part] using mem
      refine .inr ⟨⟨".rsrc",.inside 0,0,3,false,none⟩,0,0,rfl,rfl,begins,?_⟩
      rw [filled_is,show entry.offset = 72 from rfl,word]; rfl
    · rw [begins] at ha; cases ha; rw [Nat.zero_add]; rfl
  · intro k a h
    rw [parts_are]
    refine ⟨(part,0),by simp,?_⟩
    simp [starts,Std.HashMap.getElem?_insert] at h
    exact h.1.symm
  · rw [parts_are]; intro p mem
    obtain rfl : p = (part,0) := by simpa using mem.symm
    exact begins

def bytes : Slice Std.U8 := .from (file.data.toList.map fun b => ⟨b.toBitVec⟩) (by rw [List.length_map]; show file.size ≤ _; rw [size]; scalar_tac)
def data : Slice Std.U8 := .from [7#u8,8#u8] (by simp; scalar_tac)

#guard match (tree.data bytes 0#u32 96#u32 2#u32).match with
  | .ok (some out) => out.val == data.val
  | _ => false

/-- The claim finds the two bytes at 96. -/
theorem taken (run : tree.data bytes 0#u32 96#u32 2#u32 = ok (some data)) :
    (List.range 2).mapM (fun i => memory.number (96+i) 1) = Except.ok [7,8] := by
  have h := ResourceTake.data_right (l := link) stands (by decide) (p := (part,0)) (by rw [parts_are]; rfl) usual (q := entry) (by simp [part]) (by decide +kernel) rfl
    (t := ⟨".rsrc",.inside 0,0,3,false,none⟩) (sec := part) (k := 0) rfl rfl (by rw [parts_are]; simp) usual run (by simp only [bytes,part,Slice.from_val,List.map_map]; rfl) rfl
    (by rw [filled_is]; exact word) (by
      intro r mem i lt
      obtain rfl : r = entry := by simpa [part] using mem
      simp [Under,entry]; omega) (address := 96) (by decide +kernel)
  simpa [data] using h

#print axioms taken
end ResourceTakeExample

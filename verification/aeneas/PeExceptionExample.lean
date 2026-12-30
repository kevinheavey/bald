import PeExceptionStage
import PeLinkRowsFilled

/-! `table_rowed` for a program with one object, which has one function of 16 bytes and its exception row. The function is at 0x1000 and its record at 0x2000. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
open PeLink PeLink.Meaning PeLink.Link Relr
open CoreLink.Patch (Put)
namespace PeExceptionExample

def text : PeLink.Section := { (default : PeLink.Section) with «name» := ".text", flags := 0x60000020, align := some 16, size := 16 }
def unwind : PeLink.Section := { (default : PeLink.Section) with «name» := ".xdata", flags := 0x40000040, align := some 4, size := 4 }
def before : ByteArray := ⟨#[0,0,0,0, 16,0,0,0, 0,0,0,0]⟩
def after : ByteArray := ⟨#[0,0x10,0,0, 0x10,0x10,0,0, 0,0x20,0,0]⟩
def pdata : PeLink.Section := { (default : PeLink.Section) with «name» := ".pdata", flags := 0x40000040, align := some 4, size := 12, data := before, fixups := #[⟨0,3,0,0⟩,⟨4,3,0,0⟩,⟨8,3,1,0⟩] }
def input : ObjectFile := { (default : ObjectFile) with path := "f.obj", machine := some .x64, sections := #[text,pdata,unwind], symbols := #[⟨"f",.inside 0,0,3,true,none⟩,⟨".xdata",.inside 2,0,3,false,none⟩] }
def link : Meaning.Link := ⟨{ job := { Style.microsoft.job with machine := some .x64 } },none,{ files := #[.object { (default : ObjectFile) with path := "own" },.object input] }⟩
def image : Image := { place := (({} : Std.HashMap Thing Nat).insert (.part 1 0) 0x1000).insert (.part 1 2) 0x2000 }
private theorem code : image.at (.part 1 0) = some 0x1000 := by
  simp [Image.at,image]
  rw [Std.HashMap.getElem_insert]; simp
private theorem records : image.at (.part 1 2) = some 0x2000 := by simp [Image.at,image]
private theorem split : ".pdata".splitOn "$" = [".pdata"] := by
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  iterate 6 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [String.splitOnAux,ite_eq_left (by decide)]
  decide +kernel
private theorem named : isRows link.options.job pdata.name = true := by
  unfold isRows ownName
  rw [show pdata.name = ".pdata" from rfl,split]
  decide +kernel
private theorem to_code : link.referent 1 0 = .ok (.place (.part 1 0) 0) := by decide +kernel
private theorem to_records : link.referent 1 1 = .ok (.place (.part 1 2) 0) := by decide +kernel

def row (p : Nat) : ByteArray := match p with
  | 0 => before
  | 1 => ⟨#[0,0x10,0,0, 16,0,0,0, 0,0,0,0]⟩
  | 2 => ⟨#[0,0x10,0,0, 0x10,0x10,0,0, 0,0,0,0]⟩
  | _ => after

private theorem put (p : Nat) (h : p < 3) : Put (row p) (row (p+1)) (4*p) 4 (Elf.number (row (p+1)) (4*p) 4) := by
  have sizes : ∀ p < 4, (row p).size = 12 := by decide +kernel
  have all : ∀ p < 3, ∀ i < 12, i < 4*p ∨ 4*p+4 ≤ i → (row (p+1)).data[i]? = (row p).data[i]? := by decide +kernel
  refine ⟨by rw [sizes p (by omega)]; omega,(sizes _ (by omega)).trans (sizes _ (by omega)).symm,rfl,fun i out => ?_⟩
  by_cases lt : i < 12
  · exact all p h i lt out
  · rw [Array.getElem?_eq_none (by show (row (p+1)).size ≤ i; rw [sizes _ (by omega)]; omega),Array.getElem?_eq_none (by show (row p).size ≤ i; rw [sizes _ (by omega)]; omega)]

theorem whole {b : ByteArray} {base : Nat} (at_ : ∀ j, j < 12 → b.data[base+0+j]? = after.data[j]?) : RowsIn link image b base 0 1 1 pdata where
  file := ⟨input,rfl,rfl,by decide +kernel⟩
  rows := named
  whole := by decide +kernel
  step := by decide
  tidy := by decide +kernel
  apart := by
    rw [show pdata.fixups.toList.filterMap link.span = [(0,4),(4,4),(8,4)] by decide +kernel]
    simp [CoreLink.Patch.Clear]
  functions := by
    intro i lt
    obtain rfl : i = 0 := by have : pdata.data.size/rowSize link.options.machine = 1 := by decide +kernel
                             omega
    simp [byOffset,pdata]
  is := by
    refine ⟨after,at_,?_⟩
    refine .field (by decide +kernel) (put 0 (by decide)) ⟨1,0,0,0x1000,to_code,code,by decide +kernel⟩ ?_
    refine .field (by decide +kernel) (put 1 (by decide)) ⟨1,0,0,0x1000,to_code,code,by decide +kernel⟩ ?_
    exact .field (by decide +kernel) (put 2 (by decide)) ⟨1,2,0,0x2000,to_records,records,by decide +kernel⟩ .done

/-- The table is after four other bytes of the file. -/
def table : exceptions.Table := { rva := 0x3000#u64, file_off := 4#u64, size := 12#u64, reserve := (0#u64,0#u64), arm64 := false, i386 := false }
def bytes : List UInt8 := [9,9,9,9] ++ after.data.toList
def file : List Std.U8 := bytes.map fun b => ⟨b.toBitVec⟩

private theorem others : isRows link.options.job text.name = false ∧ isRows link.options.job unwind.name = false := by
  unfold isRows ownName
  rw [show text.name = ".text" from rfl,show unwind.name = ".xdata" from rfl,show ".text".splitOn "$" = [".text"] by
    unfold String.splitOn
    rw [ite_eq_right (by decide)]
    iterate 5 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
    rw [String.splitOnAux,ite_eq_left (by decide)]
    decide +kernel,show ".xdata".splitOn "$" = [".xdata"] by
    unfold String.splitOn
    rw [ite_eq_right (by decide)]
    iterate 6 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
    rw [String.splitOnAux,ite_eq_left (by decide)]
    decide +kernel]
  decide +kernel

private theorem sole {f n : Nat} {s : PeLink.Section} {i : Nat} (h : link.RowOf image f n s i) : f = 1 ∧ n = 1 ∧ s = pdata ∧ i = 0 := by
  obtain ⟨o,ho,hs,_⟩ := h.file
  have rows := h.rows
  match f, n with
  | 0, n => cases ho; simp at hs; exact absurd hs (by simp [show (default : ObjectFile).sections = #[] from rfl])
  | 1, 1 =>
    cases ho
    obtain rfl : s = pdata := (Option.some.inj hs).symm
    have := h.inside
    rw [show pdata.data.size/rowSize link.options.machine = 1 by decide +kernel] at this
    exact ⟨rfl,rfl,rfl,by omega⟩
  | 1, 0 => cases ho; obtain rfl : s = text := (Option.some.inj hs).symm; exact absurd rows (by rw [others.1]; decide)
  | 1, 2 => cases ho; obtain rfl : s = unwind := (Option.some.inj hs).symm; exact absurd rows (by rw [others.2]; decide)
  | 1, n+3 => cases ho; simp [input] at hs
  | f+2, n => simp [Meaning.Link.object?,link] at ho

private theorem there : ∀ j, j < 12 → (⟨bytes.toArray⟩ : ByteArray).data[4+0+j]? = after.data[j]? := by decide +kernel

/-- **The table says where the function and its record are.** -/
theorem rowed : Rowed link image (PeExceptionStage.rows table file) [] := by
  have size : pdata.data.size = 12 := by decide +kernel
  have h := PeExceptionStage.table_rowed (l := link) (im := image) (t := table) (file := file) (b := ⟨bytes.toArray⟩) (own := []) rfl ?_ (by decide +kernel) (by decide)
    (fun f n s i row => ?_) (fun i lt => ?_)
  · rwa [ite_eq_right (by decide +kernel)] at h
  · intro p
    by_cases lt : p < 16
    · have all : ∀ p < 16, Elf.bytes ⟨bytes.toArray⟩ p = ((file[p]?).map (·.val)).getD 0 := by decide +kernel
      exact all p lt
    · rw [List.getElem?_eq_none (by rw [show file.length = 16 by decide +kernel]; omega)]
      unfold Elf.bytes
      rw [dite_eq_right_iff.mpr fun h => absurd h (by rw [show (⟨bytes.toArray⟩ : ByteArray).size = 16 by decide +kernel]; exact lt)]
      rfl
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := sole row
    exact ⟨0,whole there,by rw [size]; decide +kernel⟩
  · have : ExceptionSort.used table/rowSize link.options.machine = 1 := by decide +kernel
    obtain rfl : i = 0 := by omega
    exact .inr ⟨1,1,pdata,0,whole there,by omega,by rw [size]; decide⟩

#print axioms rowed
end PeExceptionExample

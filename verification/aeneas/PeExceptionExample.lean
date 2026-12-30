import PeExceptionStage
import PeLinkRowsFilled
import PeLinkMembers
import PeLinkShown
import ExceptionCases

/-! `table_rowed` and `exceptions_stage` for the program of `PeLinkShown`, with the object that Bald linked. The function is at 0x1000 and its record at 0x2000. Clang also
writes empty sections for data, which are left out here. `#guard` runs Bald's function. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
open PeLink PeLink.Meaning PeLink.Link Relr
open CoreLink.Patch (Put)
namespace PeExceptionExample
set_option maxRecDepth 100000

def text : PeLink.Section := { (default : PeLink.Section) with «name» := ".text", flags := 0x60000020, align := some 16, size := 11 }
def unwind : PeLink.Section := { (default : PeLink.Section) with «name» := ".xdata", flags := 0x40000040, align := some 4, size := 8 }
def before : ByteArray := ⟨#[0,0,0,0, 11,0,0,0, 0,0,0,0]⟩
def after : ByteArray := ⟨#[0,0x10,0,0, 11,0x10,0,0, 0,0x20,0,0]⟩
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
  | 1 => ⟨#[0,0x10,0,0, 11,0,0,0, 0,0,0,0]⟩
  | 2 => ⟨#[0,0x10,0,0, 11,0x10,0,0, 0,0,0,0]⟩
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

/-- The table is at 0x3000 and 2048 bytes into the file. -/
def table : exceptions.Table := { rva := 0x3000#u64, file_off := 2048#u64, size := 12#u64, reserve := (0#u64,0#u64), arm64 := false, i386 := false }
def list : List Std.U8 := Shown.bytes.map fun b => ⟨b.toBitVec⟩
def file : Slice Std.U8 := .from list (by rw [show list.length = 2560 by decide +kernel]; scalar_tac)
def directory : Array Std.U64 2#usize := Array.make 2#usize [0x3000#u64,12#u64]

private theorem split_text : ".text".splitOn "$" = [".text"] := by
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  iterate 5 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [String.splitOnAux,ite_eq_left (by decide)]
  decide +kernel
private theorem split_xdata : ".xdata".splitOn "$" = [".xdata"] := by
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  iterate 6 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [String.splitOnAux,ite_eq_left (by decide)]
  decide +kernel

private theorem others : isRows link.options.job text.name = false ∧ isRows link.options.job unwind.name = false := by
  unfold isRows ownName
  rw [show text.name = ".text" from rfl,show unwind.name = ".xdata" from rfl,split_text,split_xdata]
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

private theorem there : ∀ j, j < 12 → Shown.file.data[2048+0+j]? = after.data[j]? := by decide +kernel

private theorem same (p : Nat) : Elf.bytes Shown.file p = ((file.val[p]?).map (·.val)).getD 0 := by
  have all : ∀ l : List UInt8, Elf.bytes ⟨l.toArray⟩ p = (((l.map fun b => (⟨b.toBitVec⟩ : Std.U8))[p]?).map (·.val)).getD 0 := by
    intro l
    unfold Elf.bytes
    by_cases lt : p < l.length
    · have in_ : p < (⟨l.toArray⟩ : ByteArray).size := lt
      simp only [in_,_root_.dite_true,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]
      rfl
    · have out : ¬p < (⟨l.toArray⟩ : ByteArray).size := lt
      simp only [out,_root_.dite_false,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_lt lt)]
      rfl
  rw [show file.val = list from Slice.from_val ..]
  exact all Shown.bytes

/-- **The table says where the function and its record are.** -/
theorem rowed : Rowed link image (PeExceptionStage.rows table file.val) [] := by
  have size : pdata.data.size = 12 := by decide +kernel
  have h := PeExceptionStage.table_rowed (l := link) (im := image) (t := table) (file := file.val) (b := Shown.file) (own := []) rfl ?_ (by decide +kernel) (by decide)
    (fun f n s i row => ?_) (fun i lt => ?_)
  · rwa [ite_eq_right (by decide +kernel)] at h
  · exact same
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := sole row
    exact ⟨0,whole there,by rw [size]; decide +kernel⟩
  · have : ExceptionSort.used table/rowSize link.options.machine = 1 := by decide +kernel
    obtain rfl : i = 0 := by omega
    exact .inr ⟨1,1,pdata,0,whole there,by omega,by rw [size]; decide⟩

private theorem two {t : Thing} {a : Nat} (h : (t,a) ∈ image.place.toList) : (t = .part 1 0 ∧ a = 0x1000) ∨ (t = .part 1 2 ∧ a = 0x2000) := by
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at h
  simp only [image,Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i e; exact .inr ⟨(by simpa using e : Thing.part 1 2 = t).symm,(Option.some.inj h).symm⟩
  · split at h
    · rename_i e; exact .inl ⟨(by simpa using e : Thing.part 1 0 = t).symm,(Option.some.inj h).symm⟩
    · simp at h

private theorem unlisted : Meaning.listed link.options.job text.name = false ∧ Meaning.listed link.options.job unwind.name = false ∧ Meaning.listed link.options.job pdata.name = false := by
  unfold Meaning.listed ownName
  rw [show text.name = ".text" from rfl,show unwind.name = ".xdata" from rfl,show pdata.name = ".pdata" from rfl,split_text,split_xdata,split]
  decide +kernel

private theorem places : Places link (fun t => (image.at t).isSome) image where
  all _ := rfl
  aligned := by
    intro f n a s h hs
    rcases two (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h) with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> cases e <;> obtain rfl := (Option.some.inj hs).symm <;> exact .inr (by decide +kernel)
  apart := by
    rw [show image.jumps link.options.machine = [] by simp [Image.jumps,image],List.append_nil]
    have keys := (Std.HashMap.distinct_keys_toList (m := image.place)).imp_of_mem (S := fun p q : Thing × Nat => p ∈ image.place.toList ∧ q ∈ image.place.toList ∧ p.1 ≠ q.1)
      fun mp mq h => ⟨mp,mq,by simpa using h⟩
    refine List.Pairwise.filterMap _ (fun p q h u hu v hv => ?_) keys
    obtain ⟨mp,mq,ne⟩ := h
    have code_ : link.span? image (.part 1 0,0x1000) = some ⟨0x1000,11,.alone⟩ := by decide +kernel
    have records_ : link.span? image (.part 1 2,0x2000) = some ⟨0x2000,8,.alone⟩ := by decide +kernel
    obtain ⟨p,a⟩ := p
    obtain ⟨q,b⟩ := q
    rcases two mp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases two mq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact absurd rfl ne
    · rw [code_] at hu; rw [records_] at hv; cases hu; cases hv; exact .inl (by decide)
    · rw [records_] at hu; rw [code_] at hv; cases hu; cases hv; exact .inr (.inl (by decide))
    · exact absurd rfl ne
  tables := by
    rintro ⟨title,ms⟩ mem ⟨m,mm,_⟩
    have is := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    have mm : m ∈ (link.tables image).getD title [] := by rw [Std.HashMap.getD_eq_getD_getElem?,is]; exact mm
    obtain ⟨f,o,n,ho,h⟩ := (tables_mem link _ title m).mp mm
    obtain ⟨_,_,hs,_,yes,_⟩ := member_is h
    exfalso
    match f, n with
    | 0, n => cases ho; exact absurd hs (by simp [show (default : ObjectFile).sections = #[] from rfl])
    | 1, 0 => cases ho; rw [show m.section_ = text from (Option.some.inj hs).symm,unlisted.1] at yes; cases yes
    | 1, 1 => cases ho; rw [show m.section_ = pdata from (Option.some.inj hs).symm,unlisted.2.2] at yes; cases yes
    | 1, 2 => cases ho; rw [show m.section_ = unwind from (Option.some.inj hs).symm,unlisted.2.1] at yes; cases yes
    | 1, n+3 => cases ho; simp [input] at hs
    | f+2, n => simp [Meaning.Link.object?,link] at ho
  base := by
    intro title a h
    rcases two (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h) with ⟨e,_⟩ | ⟨e,_⟩ <;> cases e

private theorem ruled : link.Ruled := by
  refine ⟨⟨.rva,.bytes 4 .either⟩,by decide +kernel,fun f o n s ho hs _ _ => ?_⟩
  match f, n with
  | 0, n => cases ho; exact absurd hs (by simp [show (default : ObjectFile).sections = #[] from rfl])
  | 1, 0 | 1, 1 | 1, 2 => cases ho; obtain rfl := (Option.some.inj hs).symm; decide +kernel
  | 1, n+3 => cases ho; simp [input] at hs
  | f+2, n => simp [Meaning.Link.object?,link] at ho

#guard match (exceptions.write (σ := Unit) .alone file table false none).match with
  | .ok (.Ok out,after_) => out.val == directory.val && after_.val == file.val
  | _ => false

/-- **The exception rows are right.** -/
theorem right {σ : Type} [Foreign σ] [Calls σ] (run : exceptions.write (σ := σ) .alone file table false none = ok (.Ok directory,file)) : Excepted link Shown.output image := by
  refine PeExceptionStage.exceptions_stage (own := []) run rfl (by decide) rfl ⟨fun p _ _ => same p,by decide +kernel,fun _ => ⟨⟨".pdata",12288,12,2048,512,true,false,false⟩,by decide +kernel,rfl,rfl,by decide +kernel⟩⟩
    Shown.formed rfl places rfl ruled ?_ ⟨by simp [show Shown.output.view.imports.toList = [] from rfl],by simp [show Shown.output.view.relocations.toList = [] from rfl],
      by simp [image],by simp,by simp [show Shown.output.handlers = [] from rfl]⟩
  rw [ite_eq_right (by decide +kernel)]
  exact rowed

/-- Nothing changes here outside the one row. -/
theorem around {σ : Type} [Foreign σ] [Calls σ] {out r} (run : exceptions.write (σ := σ) .alone file table false none = ok (.Ok r,out)) :
    Edited (LinkBytes.bytes file.val) (LinkBytes.bytes out.val) [(table.file_off.val,ExceptionSort.used table+table.reserve.2.val)] :=
  PeExceptionStage.table_edited rfl run

#print axioms rowed
#print axioms right
#print axioms around
end PeExceptionExample

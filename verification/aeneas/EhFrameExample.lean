import EhFrameWalk
import CieAccepts

/-! What a compiler writes for one function: a header with `zR`, and a description of 16 bytes of code. The relocation of the code address is at 48, behind the section. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read
open Relr.Elf.Objects (Section FileInfo)
namespace EhFrameExample

def file : List Std.U8 :=
  [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,
   20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def data : Slice Std.U8 := .from (file.take 48) (by simp [file]; scalar_tac)
def section_ : Section := ⟨2,1,2,0,48,0,0,0⟩
/-- Section 1 has the code, and symbol 1 stands for it. -/
def info : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0,16,0,0,0⟩,section_],0,#[⟨[],0,0,0,0,0⟩,⟨[],1,3,0,0,0⟩]⟩

theorem holds : EhFrame.Holds file section_ data := ⟨by decide,by decide +kernel⟩

open EhFrame
deriving instance DecidableEq for Frame

/-- The reader finds the header, and one description for the relocation, whose code address is at 32 (`walks`, `ordered`). -/
theorem walks_example : ∃ r e es, records data .Little = ok r ∧ Walk r (e :: es) ∧ Is data.val 0 24 0 e ∧ es.length = 1 ∧ 24+8 ≤ Relr.Elf.number (LinkBytes.bytes file) 48 8 := by
  obtain ⟨r,e,es,run,walk,first,rest⟩ := walks (ps := [48]) (f := info) holds (by decide) (by decide +kernel)
  obtain ⟨_,low,count⟩ := ordered rest
  exact ⟨r,e,es,run,walk,first,count,low 48 List.mem_cons_self⟩

/-- The header is a record whose body has the bytes behind its two words (`contents`). -/
theorem contents_example : ∃ x : Record, ∃ s b, next ⟨data,0#usize,false,false⟩ = ok (some (.Ok (.Record x)),s) ∧ x.end = ok s.offset ∧ x.body = ok b ∧ b.val = (file.drop 8).take 16 := by
  obtain ⟨item,s,run,answers⟩ := step ⟨data,0#usize,false,false⟩ rfl (by decide)
  rw [show frame false (data.val.drop (0#usize : Std.Usize).val) = .record false 4 4 20 from by decide +kernel] at answers
  obtain ⟨e,x,b,rfl,rfl,stop,body,is⟩ := contents _ _ _ false 4 4 20 rfl (by decide) (by decide) answers
  exact ⟨x,s,b,run,stop,body,is.trans (by decide +kernel)⟩

/-- Behind the last record there is no more, however often one asks (`final`). -/
theorem final_example : ∃ s, next ⟨data,48#usize,false,false⟩ = ok (none,s) ∧ next s = ok (none,s) := by
  have run := ended ⟨data,48#usize,false,false⟩ (.inr (by decide))
  exact ⟨_,run,final _ _ _ run (by simp)⟩

open CieRead CieReader bald_eh_frame_read.augmentation
/-- Bald reads the header, since the Lean linker accepts it (`accepts`), and both find the same encoding of code addresses (`agree`). -/
theorem accepts_example : ∃ c, cie false 8 false ((file.drop 0).take (24-0)) = .ok c ∧ c.1.fde.val = 0x1b := by
  obtain ⟨⟨c,flag⟩,run⟩ := CieAccepts.accepts (l := file) (p := 0) (stop := 24) (by decide) (by decide) (by decide +kernel)
  exact ⟨_,run,CieAgrees.agree run (by decide +kernel)⟩

def header : Slice Std.U8 := .from (file.take 24) (by simp [file]; scalar_tac)

/-- The reader for patches and the scanner find the same encoding in it (`replacement_agrees`). -/
theorem replacement_example : ∃ x, replacement_cie header = ok (.Ok x) ∧ fde_encoding header 8#usize .All = ok (.Ok x.fde) := by
  obtain ⟨out,run,is⟩ := parse_exact true header 8#usize .All
  have good : (match cie true 8 false header.val with | .ok _ => true | .error _ => false) = true := by decide +kernel
  change Gives _ (cie true 8 false header.val) out at is
  cases c : cie true 8 false header.val with
  | error f => rw [c] at good; cases good
  | ok p =>
    rw [c] at is
    cases out with
    | Err _ => exact is.elim
    | Ok x =>
      have run : replacement_cie header = ok (.Ok x) := by unfold replacement_cie; rw [run]
      exact ⟨x,run,replacement_agrees header x run (.inl (by decide +kernel))⟩

/-- The same header in version 4, for addresses of 8 bytes and no segments. -/
def four : Slice Std.U8 := .from
  [22#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,4#u8,122#u8,82#u8,0#u8,8#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- A number of one byte. -/
theorem one (signed : Bool) (b : Std.U8) (n : Int) (h : b.val < 128 ∧ (bald_binary_read.fits signed (bald_binary_read.number signed [b]) = true) ∧ bald_binary_read.number signed [b] = n) :
    bald_binary_read.decoded signed [b] = (.number n,[b].length) := by
  obtain ⟨low,fits,is⟩ := h
  rw [is] at fits
  simp [bald_binary_read.decoded,low,is,fits]

/-- GNU ld's scan reads it, and that of LLD refuses the version (`version_four`). -/
theorem four_example : fde_encoding four 8#usize .All = ok (.Ok 27#u8) ∧ ∃ f, fde_encoding four 8#usize .UntilFirstR = ok (.Err f) ∧ Reports f ⟨.UnsupportedVersion 4#u8,8⟩ := by
  obtain ⟨no,yes⟩ := version_four four 8#usize (four.val.take 8) [1#u8] [120#u8] [16#u8] [12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8] 8#u8 0#u8 27#u8 (by simp [four]) (by simp [four])
    ⟨1,one _ _ _ (by decide +kernel)⟩ ⟨-8,one _ _ _ (by decide +kernel)⟩ ⟨16,one _ _ _ (by decide +kernel)⟩
  rw [ite_eq_left (by simp)] at yes
  exact ⟨yes,no⟩

#print axioms contents_example
#print axioms final_example
#print axioms accepts_example
#print axioms replacement_example
#print axioms four_example
#print axioms walks_example
end EhFrameExample

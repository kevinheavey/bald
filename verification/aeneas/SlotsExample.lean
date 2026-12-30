import SectionSlots
import SectionThreads
import SlotsProgram

/-! The assumptions about accesses that keep their word of the GOT hold together, for the three instructions of `SlotsProgram`. -/
open Aeneas Aeneas.Std Result
namespace SlotsExample
open SystemLink SystemLink.Meaning SystemLink.Stages

def before : List Std.U8 := SlotsProgram.text.map Apply.byte
def after : List Std.U8 := SlotsProgram.loaded.map Apply.byte

/-- What the reference calls the addresses of a symbol and of its words. -/
def meaning (symbol : Nat) : SystemLink.Meaning := ⟨symbol,symbol,0,(fun | .address => 0x4000d0 | _ => 0x4000d8),0,0,0x4000e8,0⟩
def known (type : Std.U32) (offset : Std.Usize) (symbol : Nat) (addend : Std.I64) (rule : Rule) : Apply.Known :=
  ⟨⟨0#u64,0#u64,addend⟩,type,0#u32,offset,0#i64,addend,meaning symbol,0x4000b0+offset.val,rule⟩

def address : Apply.Known := known 42#u32 7#usize 0x4000b0 (-4)#i64 (.whole (.slotRelative .address) 4 .signed)
def distance : Apply.Known := known 22#u32 14#usize 0x4000e0 (-4)#i64 (.whole (.slotRelative .threadOffset) 4 .signed)
def number : Apply.Known := known 23#u32 21#usize 0x4000e0 0#i64 (.whole .threadOffset 4 .signed)

theorem fields : Steps.Field address 3 before after ∧ Steps.Field distance 3 before after ∧ Steps.Field number 0 before after := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel

theorem symbols : SlotsProgram.code.relocs[0]!.symbol = 1 ∧ SlotsProgram.code.relocs[1]!.symbol = 2 ∧ SlotsProgram.code.relocs[2]!.symbol = 2 := by decide
theorem words : address.meaning.slot .address = 0x4000d0 ∧ distance.meaning.slot .threadOffset = 0x4000d8 := ⟨rfl,rfl⟩
theorem parts : (address.offset.val-3,address.rule.width+3) = (4,7) ∧ (distance.offset.val-3,distance.rule.width+3) = (11,7) ∧ (number.offset.val-0,number.rule.width+0) = (21,4) := by decide

theorem loaded_ {c : Case} (there_ : SlotsProgram.There c) : ∀ q (h : q < after.length), Relr.Elf.bytes c.bytes (176+q) = after[q].val := by
  intro q h
  have long : after.length = 32 := by decide
  have lt : q < 32 := h.trans_eq long
  rw [there_.bytes q (lt.trans_eq (by decide : 32 = SlotsProgram.loaded.length))]
  have same : ∀ q (h : q < 32), some (SlotsProgram.loaded[q]'h) = (after[q]?).map (·.val) := by decide +kernel
  have := same q lt
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

/-- **The claim accepts the instructions as they are.** The file has the section `after`, made from `before`. -/
theorem kept_right : ∃ c : Case, File.open c.bytes (some (0,0)) = .ok c.file ∧ (∀ q (h : q < after.length), Relr.Elf.bytes c.bytes (176+q) = after[q].val) ∧
    Steps.Right c 0x4000b0 0 SlotsProgram.code none (fun _ => false) before after ⟨0,false,(4,7),fun _ => True⟩ ∧
    Steps.Right c 0x4000b0 0 SlotsProgram.code none (fun _ => false) before after ⟨1,false,(11,7),fun _ => True⟩ ∧
    Steps.Right c 0x4000b0 0 SlotsProgram.code none (fun _ => false) before after ⟨2,false,(21,4),fun _ => True⟩ := by
  obtain ⟨f,opened,own,facts⟩ := SlotsProgram.opens
  have there_ := SlotsProgram.there own facts
  have bytes := loaded_ there_
  have placed : ∀ {x : Apply.Known} {lead n : Nat}, Steps.Field x lead before after → X86.rule x.type.val = some x.rule → lead ≤ x.offset.val → x.offset.val+x.rule.width ≤ 32 →
      SlotsProgram.code.relocs[n]!.code = x.type.val → SlotsProgram.code.relocs[n]!.addend = x.addend.val → SlotsProgram.code.relocs[n]!.offset = x.offset.val → x.address = 0x4000b0+x.offset.val →
      x.rule.holds x.field.value = true → Steps.Placed (SlotsProgram.case f) 0x4000b0 176 SlotsProgram.code x lead before after n := fun a b c d e g h i j =>
    ⟨a,b,c,d,e,g,h,i,rfl,by decide +kernel,there_.near,bytes,j,there_.still _ _⟩
  refine ⟨SlotsProgram.case f,by rw [show (SlotsProgram.case f).bytes = f.bytes from rfl,own]; exact opened,bytes,?_,?_,?_⟩
  · rw [← parts.1]
    exact Steps.address_right (x := address) (lead := 3) (placed fields.1 rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel))
      (.inl ⟨rfl,by decide⟩) rfl (by decide) (by rw [symbols.1,words.1]; exact there_.address) _
  · rw [← parts.2.1]
    exact Steps.slot_right (x := distance) (lead := 3) (t := .threadOffset) (placed fields.2.1 rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel))
      rfl rfl (by decide) (by rw [symbols.2.1,words.2]; exact there_.distance) nofun nofun _
  · rw [← parts.2.2]
    refine Steps.distance_right (x := number) (lead := 0) (placed fields.2.2 rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel))
      (by decide) (.inl ⟨rfl,rfl,?_⟩) (.inr ⟨⟨0,2,0,by rw [symbols.2.2]; exact SlotsProgram.place_x⟩,?_,by rw [symbols.2.2]; exact SlotsProgram.stands_x f 0⟩) _
    · unfold Case.block; rw [there_.template]; rfl
    · rw [there_.template]; rfl

/-- **The call through a descriptor may stay** if the descriptor does (`keeps`). -/
theorem call_kept : ∃ c : Case, File.open c.bytes (some (0,0)) = .ok c.file ∧ Steps.Right c 0x4000b0 0 SlotsProgram.code none (fun _ => true) before after ⟨3,false,(25,2),fun _ => True⟩ := by
  obtain ⟨f,opened,own,facts⟩ := SlotsProgram.opens
  have there_ := SlotsProgram.there own facts
  refine ⟨SlotsProgram.case f,by rw [show (SlotsProgram.case f).bytes = f.bytes from rfl,own]; exact opened,?_⟩
  exact Steps.call_right (by decide) (by decide) rfl there_.near (loaded_ there_) (by decide) (by decide +kernel) (fun q _ _ => by revert q; decide +kernel) _

/-- A table with the address of `f`: the word at 0x4000d0, as a section of its own. -/
def table : Contribution := ⟨3,".data.rel.ro",1,3,8,8,0,0,⟨#[0,0,0,0,0,0,0,0]⟩,#[{offset := 0, code := 1, symbol := 1, addend := 0}]⟩
def address_of_f : List Std.U8 := [0xb0,0,0x40,0,0,0,0,0].map Apply.byte

/-- **The claim accepts a word with an address.** -/
theorem pointer_kept : ∃ c : Case, File.open c.bytes (some (0,0)) = .ok c.file ∧ (∀ q (h : q < address_of_f.length), Relr.Elf.bytes c.bytes (208+q) = address_of_f[q].val) ∧
    Steps.Right c 0x4000d0 0 table none (fun _ => false) (List.replicate 8 0#u8) address_of_f ⟨0,false,(0,8),fun _ => True⟩ := by
  obtain ⟨f,opened,own,facts⟩ := SlotsProgram.opens
  have there_ := SlotsProgram.there own facts
  refine ⟨SlotsProgram.case f,by rw [show (SlotsProgram.case f).bytes = f.bytes from rfl,own]; exact opened,?_,?_⟩
  · rw [show (SlotsProgram.case f).bytes = SlotsProgram.bytes from own]; decide +kernel
  · exact Steps.pointer_right (by decide) (by decide) (p := 208) there_.table (by decide) (show (SlotsProgram.case f).points 0x4000d0 _ 0 = true from there_.address) _

#print axioms kept_right
#print axioms call_kept
#print axioms pointer_kept
end SlotsExample

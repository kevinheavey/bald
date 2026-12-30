import GotFilledExample

/-! The library of `GotFilledExample` with other words in its GOT: a descriptor of the variable `t`, which the loader writes, and a pair for the whole block, of which it writes
the module. The place in the block stays zero. Then two numbers of thread-local entries that Bald stores in a program. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning SystemLink.Stages GotFilled
namespace DescriptorExample
open GotFilledExample (slots records case t_is t_at)

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,
  0,0,0,0,0,16,0,0,0,0,0,0,24,2,0,0,0,0,0,0,24,2,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,56,1,0,0,0,0,0,0,56,17,0,0,0,0,0,0,56,17,0,0,0,0,0,0,160,0,0,0,0,0,0,0,160,0,0,0,0,0,
  0,0,8,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,216,1,0,0,0,0,0,0,216,17,0,0,0,0,0,0,216,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,232,17,0,0,0,0,0,0,36,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,248,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,48,17,0,0,0,0,0,0,6,0,0,0,0,0,
  0,0,24,17,0,0,0,0,0,0,10,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,232,16,0,0,0,0,0,0,8,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  v.machine == .x86 && v.entries == [⟨0x11e8,36,0,8⟩,⟨0x11f8,16,0,0⟩] && v.writes bytes == [(0x11e8,16),(0x11f8,8)] && v.template == some (0x11d8,16,16,8) && v.offset bytes 0x1200 8 == some 512

theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true :=
  GotStoresExample.opened (ws := [(0x11e8,16),(0x11f8,8)]) (by decide +kernel) fun w is => by
    have : w.spans bytes = #[(0x11e8,16),(0x11f8,8)] := by unfold View.spans; rw [is]; simp
    rw [this]; decide

/-- **The descriptor and the pair hold what they are for**, by the relocations of Bald. -/
theorem descriptor_right : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ c.shared = true ∧ Spots.holds c .descriptor 0 0x11e8 = true ∧ Spots.holds c .module 0 0x11f8 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨machine,entries⟩,writes⟩,block⟩,place_⟩ := all
  have by_ {a code addend : Nat} (mem : (⟨a,code,0,addend⟩ : Entry) ∈ [(⟨0x11e8,36,0,8⟩ : Entry),⟨0x11f8,16,0,0⟩]) : GotWords.By (case f) a code 0 addend := by
    refine GotWords.row_listed (c := case f) (e := ⟨a,code,0,addend⟩) machine (by rw [show (case f).view.entries = _ from entries]; exact mem) fun x other _ => ?_
    rw [show (case f).view.entries = _ from entries] at other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl <;> decide
  have zero : GotWords.Stays (case f) 0x1200 0 := by
    refine ⟨GotWords.unlisted (c := case f) ?_,?_,?_⟩
    · rw [show (case f).view.entries = _ from entries]; decide
    · unfold Case.number Case.near
      rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes 0x1200 8 = _ from place_]
      decide +kernel
    · unfold File.still
      rw [show (case f).file.bytes = bytes from own,show (case f).file.view.writes bytes = _ from writes]
      decide
  have block_ : (case f).block.1 = 0x11d8 := by unfold Case.block; rw [show (case f).view.template = _ from block]; rfl
  have same : Same slots records (case f) := ⟨machine,⟨rfl,rfl⟩,rfl,nofun,⟨block_,rfl⟩,nofun,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have owns : (case f).owns 0 0x11e0 0 = true := by
    unfold Case.owns
    rw [show (case f).place 0 = .inside 0 1 8 from rfl,show (case f).view.template = _ from block]
    have fixed : GotFilledExample.program.plan.dynamic 0 = false ∧ GotFilledExample.program.plan.kind 0 ≠ 10 ∧ Case.mergeable GotFilledExample.resolved.files[0]!.sections[1]! = false := by decide +kernel
    have home : (case f).home (0,1) 8 = some 0x11e0 := by simp [Case.home,case,GotFilledExample.places,Std.HashMap.getElem_insert]
    change (case f).stands 0 0x11e0 0 true = true
    unfold Case.stands Case.dynamic Case.indirect
    rw [show (case f).place 0 = .inside 0 1 8 from rfl,show (case f).plan.dynamic 0 = false from fixed.1]
    simp only [show (case f).link.source.files[0]! = GotFilledExample.resolved.files[0]! from rfl,fixed.2.2,home,show ((case f).plan.kind 0 == 10) = false from beq_eq_false_iff_ne.mpr fixed.2.1]
    simp
  have meant : Meant slots records (case f) 0 (.Global 0#u32) (.Global 0#u32) := .inr (.inl ⟨0x11e0#u64,by rw [show (0x11e0#u64 : Std.U64).val = 0x11e0 from rfl]; exact owns,t_is,t_at⟩)
  have one : Listed records (case f) (.TlsDesc (.Global 0#u32)) 0x11e8 :=
    listed_of (TlsRecords.descriptor (s := records) t_at (.inr rfl)) (has_of (by_ (a := 0x11e8) (code := 36) (addend := 8) (by decide)) (by rfl) (by decide +kernel)) nofun
  have two : Listed records (case f) .TlsLdIndex 0x11f8 :=
    listed_of (TlsRecords.single (s := records) rfl) (has_of (by_ (a := 0x11f8) (code := 16) (addend := 0) (by decide)) (by rfl) (by decide +kernel)) nofun
  have put : GotStores.Put slots (case f) .TlsLdIndex 0x11f8 :=
    GotStores.put_of (GotStores.single (s := slots) (x := .Loaded .Module 0#u64) (by simp [bald_output_content_tables.bald_got_types.words.Module.number,slots])) nofun nofun
  exact ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,rfl,descriptor_filled same meant rfl one,single_filled same put two zero⟩

/-- **In the program of `GotStoresExample`**, Bald stores the distance of `t` from the thread pointer with the other sign, and its place in the block. -/
theorem numbers_stored : GotStores.Gives GotStoresExample.slots (.NegTpOff (.Global 1#u32)) (some 8#u64) none ∧
    GotStores.Gives GotStoresExample.slots (.DtpOff (.Global 1#u32)) (some 0#u64) none := by
  have away : bald_output_content_tables.bald_got_types.words.Module.thread_offset GotStoresExample.slots.module (.Own 0x10b0#u64) = ok (.Stored (core.num.U64.wrapping_sub 0x10b0#u64 0x10b8#u64)) := by
    simp [bald_output_content_tables.bald_got_types.words.Module.thread_offset,GotStoresExample.slots,lift]
  have place : bald_output_content_tables.bald_got_types.words.Module.index GotStoresExample.slots.module (.Own 0x10b0#u64) =
      ok (Array.make 2#usize [.Stored 1#u64,.Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub 0x10b0#u64 0x10b0#u64) 0#u64)]) := by
    simp [bald_output_content_tables.bald_got_types.words.Module.index,bald_output_content_tables.bald_got_types.words.Module.number,GotStoresExample.slots,lift]
  have one := GotStores.negated GotStoresExample.t_is rfl away
  have two := GotStores.block (entry := .DtpOff (.Global 1#u32)) (addend := 0#i64) trivial (by rfl) GotStoresExample.t_is place
  dsimp only at one
  rw [show core.num.U64.wrapping_sub 0#u64 (core.num.U64.wrapping_sub 0x10b0#u64 0x10b8#u64) = 8#u64 by decide +kernel] at one
  rw [show GotStores.kept (.Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub 0x10b0#u64 0x10b0#u64) 0#u64)) 0#i64 = some 0#u64 by unfold GotStores.kept; exact congrArg some (by decide +kernel)] at two
  exact ⟨one,two⟩

/-- No word of the GOT of that program is a variable of it. -/
theorem words_apart : ∃ c : Case, File.open c.bytes (some (0,0)) = .ok c.file ∧ ∀ w, 0x10b8 ≤ w ∧ w+8 ≤ 0x10d8 → c.foreign w = true := by
  obtain ⟨f,opened,own,_⟩ := GotStoresExample.opens
  have apart := GotStoresExample.example_apart f
  refine ⟨GotStoresExample.case f,?_,apart⟩
  rw [show (GotStoresExample.case f).bytes = GotStoresExample.bytes from own]; exact opened

#print axioms descriptor_right
#print axioms words_apart
#print axioms numbers_stored
end DescriptorExample

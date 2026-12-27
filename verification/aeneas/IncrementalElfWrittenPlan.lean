import IncrementalElfWrittenView
import IncrementalElfJoinedSample

/-! A retained caller at 4096, a nine-byte guarded entry at 8192 and a
new executable section at 12280. Its promoted function starts at +8.
The existing slot is in the old image's rest. It is reclaimed by the
thunk, not submitted to the freed loop. -/
open Aeneas Aeneas.Std Result IncrementalElf IncrementalElf.Apply
open bald_elf_replace_arch (Machine)
open IncrementalElfNames.Cases (key)
open IncrementalElfLeads (Data)
namespace IncrementalElfWritten.Example

def piece (base start size : Nat) (buf : List Std.U8) (reads : List IncrementalElfNames.Spelling := []) : Piece :=
  ⟨⟨buf.map Moving.decode,reads,fun _ _ _ => none,fun _ _ => rfl,1,true,false,true⟩,
    base,size,start,start + size⟩

def plain : Slice Std.U8 :=
  .from [144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,195#u8] (by simp; scalar_tac)

def image (buf : Data) := buf.val ++ List.replicate 9 144#u8 ++ List.replicate 10 0#u8
def callerPiece (buf : Data) := piece 4096 0 10 buf.val [key]
def targetPiece := piece 12280 19 10 plain.val
def slotPiece (code : alloc.vec.Vec Std.U8) := piece 8192 10 9 code.val

def segments : List Segment :=
  [⟨true,0#u64,4096#u64,10#u64⟩,⟨true,10#u64,8192#u64,9#u64⟩,⟨true,19#u64,12280#u64,10#u64⟩]

def layout (buf : Data) (added : List Piece) : Layout :=
  ⟨[⟨4096,10,0,10,false,true⟩,⟨8192,9,10,9,false,true⟩,⟨12280,10,19,10,false,true⟩],
    fun _ => 8192,callerPiece buf :: added,bytes (Moving.file (image buf)),fun _ _ _ => 0,0,none⟩

def job (mode : Bool) (buf : Data) (code : alloc.vec.Vec Std.U8) : Job where
  old := layout buf []
  new := layout buf [targetPiece,slotPiece code]
  kept := [callerPiece buf]
  gone := []
  body := targetPiece
  slot := slotPiece code
  image := image buf
  mode := mode
  segments := segments
  err _ := "unmapped"
  rooms := Moving.noRooms
  kind _ _ := none
  rows := []
  section_ := ⟨12280#u64,some plain,none,true,none⟩
  guarded := true
  pc := 8192#u64
  target := 12288#u64
  code := code

variable {buf : Data} {code : alloc.vec.Vec Std.U8} (mode : Bool)

def Made (code : alloc.vec.Vec Std.U8) :=
  Machine.thunk .X86_64 true 8192#u64 12288#u64 = ok (.Ok code)

theorem nine (made : Made code) : code.val.length = 9 := by
  obtain ⟨r,h,spec⟩ := bald_elf_replace_arch.thunk_exact true 8192#u64 12288#u64
  unfold Made at made
  rw [made,ok.injEq] at h
  subst r
  obtain ⟨d,eq,_⟩ := spec
  simp [eq,bald_elf_replace_arch.disp]

theorem free : ReplacedLink.Free (layout buf [targetPiece,slotPiece code]) [callerPiece buf]
    [targetPiece,slotPiece code] where
  stays := by simp [ReplacedLink.Clear,callerPiece,piece,targetPiece,slotPiece]
  apart := by simp [ReplacedLink.Clear,targetPiece,slotPiece,piece]
  stamp := by simp [layout]
  suits p mem := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨Nat.one_dvd _,fun _ => ⟨⟨12280,10,19,10,false,true⟩,by simp [layout],by decide⟩⟩
    · exact ⟨Nat.one_dvd _,fun _ => ⟨⟨8192,9,10,9,false,true⟩,by simp [layout],by
        change 8192 ≤ 8192 ∧ 8192 + 9 ≤ 8192 + 9 ∧ (10 < 10 + 9 → 10 + 8192 = 8192 + 10 ∧ 10 + 9 ≤ 10 + 9) ∧
          (false = true → false = true) ∧ (true = true → true = true)
        decide⟩⟩

theorem prepared (ten : buf.val.length = 10) (made : Made code) : Prepared (job mode buf code) := by
  let j := job mode buf code
  have len : j.image.length = 29 := by simp [j,job,image,ten]
  have nine_ := nine made
  have located (a : Std.U64) (s : Segment) (first : segments.find? (contains a) = some s)
      (fit : s.offset.val + (a.val - s.vaddr.val) < 2^64) :
      Located j.resolve () j.rooms.val a (s.offset.val + (a.val - s.vaddr.val)) :=
    direct (rooms := []) (by simp) first fit
  have dest := located 12280#u64 ⟨true,19#u64,12280#u64,10#u64⟩ rfl (by decide)
  have entry := located 8192#u64 ⟨true,10#u64,8192#u64,9#u64⟩ rfl (by decide)
  refine ⟨⟨.refl _,.refl _,fun _ h => h,⟨rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,free,
    ?_,?_,by simp [job,layout],⟨by simp [job,Moving.noRooms],by simp [job,Moving.noRooms]⟩,
    rfl,by simp [Separate,job,Moving.noRooms],.nil,⟨rfl,dest,?_⟩,entry,rfl,rfl,?_⟩
  · change Moving.Plan j.new [] [targetPiece,slotPiece code] _ _ j.image.length
    rw [len]
    refine ⟨by simp,by simp,by simp,?_,?_⟩
    · simp [targetPiece,slotPiece,piece,plain,nine_]
    · intro p hp i _
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  · change j.image.length ≤ _
    rw [len]; scalar_tac
  · intro b eq
    change some plain = some b at eq
    cases eq
    rfl
  · intro v h
    exact core.result.Result.Ok.inj (ok_injective (h.symm.trans made))

/-- Use the actual two puts followed by finish. No postulated queue. -/
theorem executed (buf : Data) (made : Made code) :
    ∃ q, stream (job mode buf code) Moving.noRooms Moving.empty = ok (.Ok q) := by
  let j := job mode buf code
  obtain ⟨k,hk,_⟩ := mapped (segments := segments) (checked := mode) (err := j.err)
    (s := ⟨true,19#u64,12280#u64,10#u64⟩) (a := 12280#u64) rfl (by decide)
  obtain ⟨l,hl,_⟩ := mapped (segments := segments) (checked := mode) (err := j.err)
    (s := ⟨true,10#u64,8192#u64,9#u64⟩) (a := 8192#u64) rfl (by decide)
  have space : 2 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨q,hq,len⟩ := Moving.enqueue Moving.empty _ plain (by simp [plain])
    (by simp [Moving.empty,alloc.vec.Vec.new]; omega) k hk
  have ne : code.slice.val ≠ [] := List.ne_nil_of_length_pos (show 0 < code.val.length by rw [nine made]; decide)
  obtain ⟨last,put,_⟩ := Moving.enqueue q _ code.slice ne
    (by rw [len]; simp [Moving.empty,alloc.vec.Vec.new]; omega) l hl
  obtain ⟨result,nil,finished⟩ := Moving.submit (inst := j.resolve) (ctx := ()) [] (by simp) last (by simp)
  cases nil
  refine ⟨last,?_⟩
  rw [reduce (j := j) made]
  change send j.resolve () 12280#u64 plain (send j.resolve () 8192#u64 code.slice done)
    Moving.noRooms Moving.empty = _
  change bald_elf_replace_placed.put j.resolve Moving.noRooms () Moving.empty _ _ = _ at hq
  change bald_elf_replace_placed.put j.resolve Moving.noRooms () q _ _ = _ at put
  simp [send,hq,put]
  change (do let x ← bald_elf_replace_placed.finish Moving.noSegments last; ok (core.result.Result.Ok x)) = _
  simp [finished]

#print axioms nine
#print axioms free
#print axioms prepared
#print axioms executed
end IncrementalElfWritten.Example

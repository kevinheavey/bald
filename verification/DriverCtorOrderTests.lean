import DriverCtorOrderTables

/-! One RX PT_LOAD with two initializer pointers, two finalizer pointers,
an exit syscall and four distinct RET targets. The first pair reverses input
order by priority. The second pair has equal priority and follows file order. -/
namespace SystemLink.Meaning.DriverCtorOrder.Tests
open Relr.Elf LinkReference.Equivalence

def image : ByteArray :=
  let base := 0x400000
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+152) ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 1 ++
    digits 2 64 ++ digits 4 0
  let load := digits 4 1 ++ digits 4 5 ++ digits 8 0 ++ digits 8 base ++ digits 8 base ++
    digits 8 165 ++ digits 8 165 ++ digits 8 4096
  ⟨(header ++ load ++ ([161,162,163,164].flatMap fun n => digits 8 (base+n)) ++
    [0x31,0xff,0xb8,60,0,0,0,0x0f,0x05,0xc3,0xc3,0xc3,0xc3]).toArray⟩

def pointer (file index kind : Nat) (name : String) (target : Nat) : Atom :=
  ⟨file,{ (default : Contribution) with
      index, name, kind, flags := 3, align := 8, size := 8, stride := 8, data := ⟨(digits 8 target).toArray⟩ }⟩

def program : Selection :=
  { options := {}, link := ⟨{},#[]⟩, named := {0,1}
    atoms := #[pointer 0 1 14 ".init_array.200" 0x4000a2, pointer 1 1 14 ".init_array.100" 0x4000a1,
      pointer 0 2 15 ".fini_array" 0x4000a3, pointer 1 2 15 ".fini_array" 0x4000a4] }

def places (swapInit swapFini : Bool) : Places :=
  { startup := some (0,0)
    edge := (∅ : Std.HashMap String Nat).insert "__preinit_array_start" 0x400078
      |>.insert "__preinit_array_end" 0x400078
      |>.insert "__init_array_start" 0x400078 |>.insert "__init_array_end" 0x400088
      |>.insert "__fini_array_start" 0x400088 |>.insert "__fini_array_end" 0x400098
    base := (∅ : Std.HashMap (Nat × Nat) Nat).insert (0,1) (if swapInit then 0x400078 else 0x400080)
      |>.insert (1,1) (if swapInit then 0x400080 else 0x400078)
      |>.insert (0,2) (if swapFini then 0x400090 else 0x400088)
      |>.insert (1,2) (if swapFini then 0x400088 else 0x400090) }

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def opened : { f : File // File.open image (some (0,0)) = .ok f } := by
  have success : (File.open image (some (0,0))).toOption.isSome = true := by decide +kernel
  generalize File.open image (some (0,0)) = r at *
  cases r with
  | ok f => exact ⟨f,rfl⟩
  | error => contradiction

def sample (i f : Bool) : Case := ⟨program,places i f,opened.val⟩

local macro "lookups" : tactic => `(tactic|
  (simp only [address,sample,places,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_empty]
   decide +kernel))

private theorem numbered {name digits : String} {n : Nat}
    (cut : (name.dropPrefix? ".init_array.").map (·.toString) = some digits)
    (num : digits.toNat? = some n) : priority name = min n 65536 := by
  cases h : name.dropPrefix? ".init_array." with
  | none => rw [h] at cut; contradiction
  | some t =>
    rw [h,Option.map_some,Option.some.injEq] at cut
    simp only [priority,h,Option.bind_some,cut,num]
    rfl

private theorem low : priority ".init_array.100" = 100 := by
  refine numbered (digits := "100") (n := 100) (by decide +kernel) ?_
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_iff.mpr (by decide +kernel))]
  decide +kernel

private theorem high : priority ".init_array.200" = 200 := by
  refine numbered (digits := "200") (n := 200) (by decide +kernel) ?_
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_iff.mpr (by decide +kernel))]
  decide +kernel

theorem initSlots : Placed (sample false false) "init_array"
    [(1,0x400078),(0,0x400080)] 0x400078 0x400088 := by
  constructor <;> first | decide +kernel | lookups

theorem finiSlots : Placed (sample false false) "fini_array"
    [(2,0x400088),(3,0x400090)] 0x400088 0x400098 := by
  constructor <;> first | decide +kernel | lookups

theorem placed : Arrays (sample false false) := by
  constructor
  · refine ⟨[],0x400078,0x400078,?_,.nil⟩
    constructor <;> first | decide +kernel | lookups
  · refine ⟨[(1,0x400078),(0,0x400080)],0x400078,0x400088,initSlots,?_⟩
    · simp [List.pairwise_cons,Earlier]
      left
      change priority ".init_array.100" < priority ".init_array.200"
      rw [low,high]
      decide
  · refine ⟨[(2,0x400088),(3,0x400090)],0x400088,0x400098,finiSlots,?_⟩
    · simp [List.pairwise_cons,Earlier]
      decide +kernel

theorem nonempty :
    (sample false false).parts (fun d => outputName d.name == ".init_array") =
      some [(1,0x400078),(0,0x400080)] ∧
    (sample false false).parts (fun d => outputName d.name == ".fini_array") =
      some [(2,0x400088),(3,0x400090)] :=
  ⟨initSlots.parts_eq,finiSlots.parts_eq⟩

example : (File.open image none).toOption.isNone = true := by decide +kernel

theorem witness : File.open image (sample false false).places.startup = .ok (sample false false).file ∧
    Delivers Stage.tables (sample false false) := by
  refine ⟨opened.property,delivers (a := 0) (b := image) ?_ placed opened.property rfl⟩
  constructor <;> decide +kernel

private theorem fails {c : Case} {name : String} {xs : List Part} {a z : Nat}
    (h : Placed c name xs a z) (start len : Nat) (mem : (name,start,len) ∈ Case.arrays)
    (wrong : c.constructed xs = false) : ¬ Delivers Stage.tables c := by
  apply rejected
  rw [Case.startsAndStops,List.all_eq_false]
  refine ⟨(name,start,len),mem,?_⟩
  dsimp only
  rw [h.parts_eq]
  simp [wrong]

/-- Both swaps still fill the same intervals without a gap or a missing input. -/
theorem wrongPriority :
    Placed (sample true false) "init_array" [(0,0x400078),(1,0x400080)] 0x400078 0x400088 ∧
    ¬ Delivers Stage.tables (sample true false) := by
  have h : Placed (sample true false) "init_array" [(0,0x400078),(1,0x400080)] 0x400078 0x400088 := by
    constructor <;> first | decide +kernel | lookups
  refine ⟨h,fails h 25 27 (by decide) ?_⟩
  have lo : priority (sample true false).program.atoms[1]!.data.name = 100 := low
  have hi : priority (sample true false).program.atoms[0]!.data.name = 200 := high
  simp [Case.constructed,Case.inTurn,lo,hi]

theorem wrongTie :
    Placed (sample false true) "fini_array" [(3,0x400088),(2,0x400090)] 0x400088 0x400098 ∧
    ¬ Delivers Stage.tables (sample false true) := by
  have h : Placed (sample false true) "fini_array" [(3,0x400088),(2,0x400090)] 0x400088 0x400098 := by
    constructor <;> first | decide +kernel | lookups
  refine ⟨h,fails h 26 28 (by decide) ?_⟩
  simp [Case.constructed,Case.inTurn,Case.ordered,sample,program,Std.HashSet.contains_insert]
  decide +kernel

#print axioms nonempty
#print axioms witness
#print axioms wrongPriority
#print axioms wrongTie
end SystemLink.Meaning.DriverCtorOrder.Tests

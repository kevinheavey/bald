import DriverNamedRanges
import RelrObjects

/-! Focused static x86-64 ET_EXEC replay. Assemble these two objects with clang -c,
link in this order with bald -static, then pass the ELF to lean --run on this file.

    .globl _start
    .text
    _start:
      mov $60, %eax
      xor %edi, %edi
      syscall
    .section hooks,"a",@progbits
    .byte 1,2,3
    .section .rodata,"a",@progbits
    .quad __start_hooks, __stop_hooks

    .section hooks,"a",@progbits
    .balign 8
    .long 0x12345678

Project the layout dump to the hooks room, renumbered zero. The words in
.rodata observe the endpoints independently of the section and symbol rows. -/
namespace SystemLink.Stages.DriverNamedRanges.Example
open LayoutRooms Relr.Elf Relr.Elf.Objects

def first : Piece := { (default : Piece) with
  name := "hooks", file := 1, index := 3, named := true, size := 3, align := 1 }

def last : Piece := { first with file := 2, offset := 8, size := 4, align := 8 }

def room : LayoutRoom := { name := "hooks", size := 12, align := 8 }

def place (base : Nat) : Place := ⟨base,0x2000,12⟩

def input : LayoutInput :=
  { setting := { shared := false, moves := false, page := 4096, relro := true, now := false, stack := none }
    parts := [first.toLayoutPart,last.toLayoutPart], extras := [], names := ["__stop_hooks","__start_hooks"] }

def result (base start stop : Nat) : LayoutResult :=
  { rooms := #[room], pieces := [first,last], seats := []
    image := { places := #[place base], headers := [], finish := 0x200c, pointer := 0 }
    names := [("__stop_hooks",stop),("__start_hooks",start)] }

def mine (k : Nat) := [first,last].filter (·.room == k)

private theorem only {k : Nat} {r : LayoutRoom} (a : #[room][k]? = some r) :
    k = 0 ∧ r = room := by
  have := (Array.getElem?_eq_some_iff.mp a).1
  simp at this
  obtain rfl : k = 0 := by omega
  exact ⟨rfl,(Option.some.inj a).symm⟩

theorem ordinary (base start stop : Nat) : Ordinary (result base start stop) mine := by
  constructor
  · constructor
    · intro k; exact List.Perm.refl _
    · intro s m
      change s ∈ [first,last] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact ⟨room,rfl⟩
    · intro k r a
      obtain ⟨rfl,rfl⟩ := only a
      exact ⟨12,Nat.le_refl _,Chain.cons (p := first) rfl (Chain.cons (p := last) rfl (.nil 12))⟩
    · intro s m r a
      obtain ⟨_,rfl⟩ := only a
      change s ∈ [first,last] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> decide
  · change [room.name].Nodup; simp
  · intro s m r a _
    obtain ⟨_,rfl⟩ := only a
    change s ∈ [first,last] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide +kernel
  · intro k r a _ s m
    obtain ⟨rfl,rfl⟩ := only a
    change s ∈ [first,last] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  · intro k r a _
    obtain ⟨rfl,rfl⟩ := only a
    change [first,last].Pairwise _
    simp [List.pairwise_cons,first,last]
  · intro k r a _
    obtain ⟨rfl,rfl⟩ := only a
    exact ⟨rfl,rfl,place base,rfl,rfl⟩

structure Readback where
  base : Nat
  size : Nat
  start : Nat
  stop : Nat
  lowWord : Nat
  highWord : Nat

def matchesFile (o : Readback) : Bool :=
  let l := result o.base o.start o.stop
  o.size == room.size && l.ranges && l.named input && o.lowWord == o.start && o.highWord == o.stop

private theorem named_iff (base start stop : Nat) :
    (result base start stop).named input = true ↔ start = base ∧ stop = base + 12 :=
  paired (ordinary base start stop) (k := 0) (r := room) (p := place base)
    rfl rfl (by change 12 ≠ 0; decide) rfl rfl

/-- Derive the observed endpoints from the actual name check. No comparison
against an expected absolute symbol address is built into matchesFile. -/
theorem endpoints (o : Readback) (ok : matchesFile o = true) :
    let l := result o.base o.start o.stop
    l.bounds "hooks" o.start (some o.stop) = true ∧
    o.start = l.address first ∧ o.stop = l.address last + last.size ∧
    o.lowWord = o.base ∧ o.highWord = o.base + o.size := by
  simp only [matchesFile,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨size,_⟩,names⟩,lo⟩,hi⟩ := ok
  have h := ordinary o.base o.start o.stop
  obtain ⟨start,stop⟩ := (named_iff ..).mp names
  refine ⟨((bounds h (k := 0) (r := room) (p := place o.base) rfl (by decide) rfl
    (by change 12 ≠ 0; decide) _ _).1).mpr ⟨start,stop⟩,start,?_,lo.trans start,?_⟩
  · change o.stop = o.base + 8 + 4
    omega
  · rw [size]; exact hi.trans stop

theorem nonempty : (result 0x202000 0x202000 0x20200c).ranges = true ∧
    matchesFile ⟨0x202000,12,0x202000,0x20200c,0x202000,0x20200c⟩ = true := by
  have h := ranges (ordinary 0x202000 0x202000 0x20200c)
  exact ⟨h, by simp only [matchesFile, Bool.and_eq_true, h, named_iff]; decide⟩

-- A stop computed without alignment, an incorrect base, a stale relocated
-- pointer and a misplaced second piece each fail independently.
example : (result 100 100 107).named input = false := by
  rw [Bool.eq_false_iff, ne_eq, named_iff]; decide
example : (result 100 101 112).named input = false := by
  rw [Bool.eq_false_iff, ne_eq, named_iff]; decide
example : matchesFile ⟨100,12,100,112,100,111⟩ = false := by
  unfold matchesFile; exact Bool.and_eq_false_iff.mpr (.inr (by decide))
example : { result 100 100 112 with pieces := [first,{last with offset := 7}] }.ranges = false := by decide_cbv

def observe (b : ByteArray) : Except String Readback := do
  let f ← readInfoAs 8 2 b
  let some strings := f.sections[number b 62 2]? | throw "missing section names"
  let header := fun i => number b 40 8 + 64*i
  let readRow : String → Nat → Except String Relr.Elf.Objects.Section := fun (name : String) (size : Nat) => do
    let rows ← f.sections.toList.filterM fun s => do
      return (← nameAt b strings (number b (header s.index) 4)) == name.toList.map Char.toNat
    let [s] := rows | throw s!"expected one {name}"
    unless s.kind == 1 && s.flags == 2 && s.size == size && s.start + size ≤ b.size do
      throw s!"wrong extent or flags for {name}"
    pure s
  let hooks ← readRow "hooks" 12
  let words ← readRow ".rodata" 16
  let symbol : String → Except String Nat := fun (name : String) => do
    let [s] := f.symbols.toList.filter fun s => s.name == name.toList.map Char.toNat
      | throw s!"expected one {name}"
    unless s.sect == hooks.index do throw s!"wrong section for {name}"
    pure s.value
  unless number b hooks.start 8 == 0x030201 && number b (hooks.start+8) 4 == 0x12345678 do
    throw "wrong hooks payload or alignment gap"
  return ⟨number b (header hooks.index + 16) 8,hooks.size,← symbol "__start_hooks",← symbol "__stop_hooks",
    number b words.start 8,number b (words.start+8) 8⟩

#print axioms ordinary
#print axioms endpoints
#print axioms nonempty
end SystemLink.Stages.DriverNamedRanges.Example

open SystemLink.Stages.DriverNamedRanges.Example in
def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "expected a static ELF path")
  let o ← IO.ofExcept (observe (← IO.FS.readBinFile path))
  unless matchesFile o do throw (.userError "hooks boundary mismatch")
  IO.println s!"hooks [{o.start}, {o.stop}) matches both relocated words"

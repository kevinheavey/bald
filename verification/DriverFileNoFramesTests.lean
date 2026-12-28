import DriverFileNoFrames

namespace DriverFileNoFrames.Tests
open SystemLink SystemLink.Meaning Relr.Elf
open LinkReference.Equivalence (Delivers)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def base := 0x400000

/-- A code load containing a ret, a zero terminator and a search table
with space for one row. The unused row points beyond the load. -/
def image (count word : Nat) : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+196) ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let segment := fun kind flags off size align =>
    digits 4 kind ++ digits 4 flags ++ digits 8 off ++ digits 8 (base+off) ++ digits 8 (base+off) ++
    digits 8 size ++ digits 8 size ++ digits 8 align
  ⟨(header ++ segment 1 5 0 204 4096 ++ segment 0x6474e550 4 176 20 4 ++
    digits 4 0x3b031b01 ++ digits 4 20 ++ digits 4 count ++ digits 4 20 ++ digits 4 64 ++
    [0xc3,0,0,0] ++ digits 4 word).toArray⟩

def code : Contribution := ⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩
def marker : Contribution := ⟨2,".eh_frame",1,2,4,4,0,0,⟨#[0,0,0,0]⟩,#[]⟩

def program (asks register : Bool) : Selection :=
  let obj := { (default : ObjectFile) with
    path := "ret.o", machine := .x86,
    sections := if register then #[default,code,marker] else #[default,code] }
  { options := { fixed := true, frameHeader := asks }
    link := ⟨{ files := #[obj], dropped := #[{}] },#[0]⟩
    atoms := if register then #[⟨0,code⟩,⟨0,marker⟩] else #[⟨0,code⟩] }

def places (register : Bool) : Places :=
  let m := (∅ : Std.HashMap Section Nat).insert (0,1) (base+196)
  { startup := some (0,0)
    base := if register then m.insert (0,2) (base+200) else m }

theorem witness : ∃ f, File.open (image 0 0) (places false).startup = .ok f ∧
    f.view.unwind f.bytes = some (base+200,#[]) ∧
    Delivers .unwinding ⟨program true false,places false,f⟩ := by
  have headers : DriverOpenStatic.Headers (image 0 0) := by
    refine ⟨⟨?_,?_,?_,.inl ?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel
  obtain ⟨f,ok,_,_⟩ := headers.opened 0
  -- Check the lookup and its underlying mapping in one kernel reduction.
  have facts :
      (File.open (image 0 0) (some (0,0))).toOption.bind
        (fun g => g.view.unwind g.bytes) = some (base+200,#[]) ∧
      (LinkReference.segments (image 0 0)).find? (·.kind == 0x6474e550) =
        some ⟨0x6474e550,176,base+176,20,20⟩ ∧
      Relr.Mapping.mapRange (LinkReference.segments (image 0 0)) (image 0 0).size
        (base+176) 20 = some 176 ∧
      number (image 0 0) (176+8) 4 = 0 := by decide +kernel
  obtain ⟨decoded,segment,pos,count⟩ := facts
  rw [ok] at decoded
  refine ⟨f,ok,decoded,opened ?_ headers ⟨0,rfl⟩ ?_ ok⟩
  · intro i lt
    change i < 1 at lt
    rw [show i = 0 by omega]
    rfl
  · intro _ s found off mapped
    rw [segment] at found
    cases found
    cases Option.some.inj (pos.symm.trans mapped)
    exact count

/-- Changing only the row count exposes the stray record. Both settings
use the very same successfully opened file. -/
theorem stray : ∃ f, File.open (image 1 0) (places false).startup = .ok f ∧
    f.view.unwind f.bytes = some (base+200,#[(base+196,base+240)]) ∧
    Delivers .unwinding ⟨program false false,places false,f⟩ ∧
    ¬ Delivers .unwinding ⟨program true false,places false,f⟩ := by
  have test : (File.open (image 1 0) (places false).startup).toOption.map (fun f =>
      (f.view.unwind f.bytes, Case.unwinds ⟨program true false,places false,f⟩)) =
      some (some (base+200,#[(base+196,base+240)]),false) := by decide +kernel
  generalize File.open (image 1 0) (places false).startup = result at test ⊢
  cases result with
  | error => cases test
  | ok f =>
    obtain ⟨table,bad⟩ := Prod.mk.inj (Option.some.inj test)
    refine ⟨f,rfl,table,?_,?_⟩
    · have h : Absent (program false false) := by
        intro i lt
        change i < 1 at lt
        rw [show i = 0 by omega]
        rfl
      apply delivers_absent h
      intro asks
      contradiction
    · intro delivered
      let c : Case := ⟨program true false,places false,f⟩
      have good := delivered ("unwinding",c.unwinds) (by simp [Case.conditions,c]) rfl
      exact Bool.noConfusion (bad.symm.trans good)

def registration (word : Nat) : Option (Option (Array Unwind.Row) × Bool) := do
  let f ← (File.open (image 0 word) (places true).startup).toOption
  let c : Case := ⟨program false true,places true,f⟩
  return (c.listing (base+200),c.unwinds)

-- With header lookup disabled, damaging the last mapped word still
-- breaks static registration. A failed walk differs from an empty one.
#guard registration 0 == some (some #[],true)
#guard registration 4 == some (none,false)

-- Replace the second program header type with PT_NULL. The requested
-- lookup falls back to an empty table when there is no header.
def missing : Option (Option (Nat × Array Unwind.Row) × Bool) := do
  let b := ([120,121,122,123] : List Nat).foldl (fun bytes i => bytes.set! i 0) (image 1 0)
  let f ← (File.open b (places false).startup).toOption
  return (f.view.unwind f.bytes, Case.unwinds ⟨program true false,places false,f⟩)

#guard missing == some (none,true)

#print axioms witness
#print axioms stray
end DriverFileNoFrames.Tests

import DriverGNUProperties

/-! Small static x86-64 executables. The difference between the matching
and mismatched notes is one byte in the FEATURE_1_AND payload. -/
namespace DriverGNUProperties.Witness
open SystemLink SystemLink.Meaning Relr Relr.Elf

private def image (bits : Option Nat) : ByteArray :=
  let fmt : Elf.Format := {}
  let e := fmt.encode
  let addr := 0x400000
  let header := [e 8 0x010102464c457f,e 8 0,e 2 2,e 2 62,e 4 1,e 8 (addr+232),
    e 8 64,e 8 0,e 4 0,e 2 64,e 2 56,e 2 (if bits.isSome then 3 else 1),e 2 64,e 4 0]
  let size := if bits.isSome then 288 else 240
  let load := fmt.writeProgram ⟨1,5,0,addr,addr,size,size,4096⟩
  let ph := fun kind => fmt.writeProgram ⟨kind,4,240,addr+240,addr+240,48,48,8⟩
  let headers := if bits.isSome then ph 4 ++ ph 0x6474e553 else [e 112 0]
  let note := match bits with
    | none => []
    | some n =>
      -- GNU_PROPERTY_X86_ISA_1_NEEDED precedes the feature word.
      [e 4 4,e 4 32,e 4 5,e 4 0x554e47,e 4 0xc0008002,e 4 4,e 8 1,
       e 4 0xc0000002,e 4 4,e 8 n]
  -- Append each chunk to the suffix so kernel reduction traverses each chunk just once.
  (header ++ load ++ headers ++ [e 8 0xc3] ++ note).foldr (· ++ ·) ByteArray.empty

private def program (second forced : Nat) : Selection :=
  let obj := fun bits => { (default : ObjectFile) with machine := .x86, features := bits }
  { options := {fixed := true, forced}
    link := {source := {files := #[obj 3,obj second]}, bases := #[]}
    atoms := #[] }

private def places : Places := {startup := some (0,0)}

private def observe (b : ByteArray) (second forced : Nat) : Option (Option Nat × Bool) :=
  match File.open b places.startup with
  | .error _ => none
  | .ok f =>
    let c : Case := ⟨(program second forced).grown [],places,f⟩
    some (c.promised,c.featured)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem opened {r : Except String File} (ok : r.toOption.isSome) :
    r = .ok (r.toOption.get ok) := by
  cases r with
  | error => contradiction
  | ok => rfl

private theorem ok : (File.open (image (some 1)) places.startup).toOption.isSome := by decide +kernel

/-- Instantiate the header and row premises on an actual open, including
the skipped ISA property and its four bytes of padding. -/
theorem witnessed : ∃ f, File.open (image (some 1)) places.startup = .ok f ∧
    Evidence (image (some 1)) f.view 1 ∧
    (Case.mk ((program 1 0).grown []) places f).featured = true := by
  let f := (File.open (image (some 1)) places.startup).toOption.get ok
  have h : Evidence (image (some 1)) f.view 1 := by
    refine .note (s := ⟨0x6474e553,240,0x4000f0,48,48⟩) (flags := 4) (p := 240)
      (by decide +kernel) (by decide +kernel) ?_ (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    · exact ⟨⟨4,240,0x4000f0,48,48⟩,4,by decide +kernel,by decide,by decide,by decide⟩
    · refine .skip (n := 4) (next := 272) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel) ?_
      exact .feature (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  exact ⟨f,opened ok,h,(featured_iff (opened ok) h (program 1 0) []).mpr (by decide +kernel)⟩

theorem noNote : observe (image none) 0 0 = some (some 0,true) := by decide +kernel

theorem intersection : observe (image (some 1)) 1 0 = some (some 1,true) := by
  obtain ⟨f,opened,_,featured⟩ := witnessed
  have promised := beq_iff_eq.mp featured
  simp only [observe,opened,promised,featured,Case.plan]
  decide +kernel

theorem mismatch : observe (image (some 2)) 1 0 = some (some 2,false) := by decide +kernel

#guard observe (image none) 1 0 == some (some 0,false)
#guard observe (image (some 3)) 1 2 == some (some 3,true)
#guard observe ((image (some 1)).set! 284 1) 1 0 == some (none,false)

#print axioms DriverGNUProperties.featured_iff
#print axioms DriverGNUProperties.featured
#print axioms DriverGNUProperties.absent
#print axioms witnessed
#print axioms noNote
#print axioms intersection
#print axioms mismatch
end DriverGNUProperties.Witness

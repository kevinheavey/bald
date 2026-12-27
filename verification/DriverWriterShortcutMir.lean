/-! Normal-return basic blocks of bald-output write_parallel::{closure#10}.
DriverWriterShortcutCheck renders these back to the pinned rustc MIR and
checks the operands, edges and captures. Fixed operands are part of each
opcode. The two joins are cut points, never successful shortcuts. -/
namespace LinkReference.Equivalence.DriverProductionObserve.WriterShortcut

inductive Block where
  | info | ifunc | interp | eh | setTrue
  | test5 | test7 | copy4Test12 | test10 | serialTest
  | new16 | call13 | default18 | pair0 | ret
  | new25 | shared28 | serialWith | parJoin

/-- Edges are in zero, otherwise order for switchInt. -/
structure Node where
  op : Block
  zero : Nat
  other : Nat := 0

def code : Nat → Option Node
  | 0 => some ⟨.info, 1, 0⟩
  | 1 => some ⟨.test5, 2, 4⟩
  | 2 => some ⟨.ifunc, 3, 0⟩
  | 3 => some ⟨.test7, 5, 4⟩
  | 4 => some ⟨.setTrue, 6, 0⟩
  | 5 => some ⟨.interp, 6, 0⟩
  | 6 => some ⟨.eh, 7, 0⟩
  | 7 => some ⟨.copy4Test12, 8, 13⟩
  | 8 => some ⟨.test10, 9, 13⟩
  | 9 => some ⟨.new16, 10, 0⟩
  | 10 => some ⟨.call13, 11, 0⟩
  | 11 => some ⟨.default18, 12, 0⟩
  | 12 => some ⟨.pair0, 20, 0⟩
  | 13 => some ⟨.serialTest, 15, 14⟩
  | 14 => some ⟨.new25, 16, 0⟩
  | 15 => some ⟨.shared28, 17, 0⟩
  | 16 => some ⟨.serialWith, 18, 0⟩
  | 17 => some ⟨.parJoin, 18, 0⟩
  | 20 => some ⟨.ret, 0, 0⟩
  | _ => none

def Node.lines (n : Node) : List String :=
  let z := "bb" ++ toString n.zero
  let o := "bb" ++ toString n.other
  match n.op with
  | .info =>
    ["_58 = const false;",
     "_57 = const false;",
     "_56 = const false;",
     "_44 = no_retag copy ((*_1).0: &bald_layout_types::Layout<'_>);",
     "_6 = &(((*_44).4: bald_layout_types::DynamicState).0: std::option::Option<std::boxed::Box<bald_layout_types::DynInfo>>);",
     "_5 = Option::<Box<DynInfo>>::is_some(move _6) -> [return: " ++ z ++ ", unwind continue];"]
  | .test5 =>
    ["switchInt(move _5) -> [0: " ++ z ++ ", otherwise: " ++ o ++ "];"]
  | .ifunc =>
    ["_45 = no_retag copy ((*_1).0: &bald_layout_types::Layout<'_>);",
     "_8 = &(((*_45).3: bald_layout_types::SyntheticLayout).16: std::option::Option<bald_layout_types::IfuncSections>);",
     "_7 = Option::<IfuncSections>::is_some(move _8) -> [return: " ++ z ++ ", unwind continue];"]
  | .test7 =>
    ["switchInt(move _7) -> [0: " ++ z ++ ", otherwise: " ++ o ++ "];"]
  | .setTrue =>
    ["_4 = const true;",
     "goto -> " ++ z ++ ";"]
  | .interp =>
    ["_46 = no_retag copy ((*_1).0: &bald_layout_types::Layout<'_>);",
     "_9 = &(((*_46).3: bald_layout_types::SyntheticLayout).11: std::option::Option<bald_layout_merge_types::OutputSectionId>);",
     "_4 = Option::<OutputSectionId>::is_some(move _9) -> [return: " ++ z ++ ", unwind continue];"]
  | .eh =>
    ["_47 = no_retag copy ((*_1).0: &bald_layout_types::Layout<'_>);",
     "_11 = &(((*_47).3: bald_layout_types::SyntheticLayout).9: std::option::Option<bald_layout_merge_types::OutputSectionId>);",
     "_10 = Option::<OutputSectionId>::is_some(move _11) -> [return: " ++ z ++ ", unwind continue];"]
  | .copy4Test12 =>
    ["_12 = copy _4;",
     "switchInt(move _12) -> [0: " ++ z ++ ", otherwise: " ++ o ++ "];"]
  | .test10 =>
    ["switchInt(copy _10) -> [0: " ++ z ++ ", otherwise: " ++ o ++ "];"]
  | .new16 =>
    ["_48 = no_retag copy ((*_1).1: &{closure@crates/bald-output/src/lib.rs:276:24: 276:69});",
     "_16 = ImageMut::<'_>::new(copy _3) -> [return: " ++ z ++ ", unwind continue];"]
  | .call13 =>
    ["_15 = &mut _16;",
     "_14 = (copy _2, copy _15);",
     "_13 = <{closure@crates/bald-output/src/lib.rs:276:24: 276:69} as Fn<(&Par, &mut ImageMut<'_>)>>::call(copy _48, move _14) -> [return: " ++ z ++ ", unwind continue];"]
  | .default18 =>
    ["_18 = <bald_output_plt::RelAddends as Default>::default() -> [return: " ++ z ++ ", unwind: bb25];"]
  | .pair0 =>
    ["_17 = Result::<bald_output_plt::RelAddends, anyhow::Error>::Ok(move _18);",
     "_0 = (move _13, move _17);",
     "goto -> " ++ z ++ ";"]
  | .serialTest =>
    ["_49 = no_retag copy ((*_1).2: &bool);",
     "_23 = copy (*_49);",
     "switchInt(move _23) -> [0: " ++ z ++ ", otherwise: " ++ o ++ "];"]
  | .new25 =>
    ["_25 = ImageMut::<'_>::new(copy _3) -> [return: " ++ z ++ ", unwind continue];"]
  | .shared28 =>
    ["_28 = SharedMut::<'_, u8>::new(copy _3) -> [return: " ++ z ++ ", unwind continue];"]
  | .serialWith =>
    ["_24 = &mut _25;",
     "_50 = no_retag copy ((*_1).1: &{closure@crates/bald-output/src/lib.rs:276:24: 276:69});",
     "_26 = {closure@crates/bald-output/src/lib.rs:329:17: 329:22} { content_side: copy _50, par: copy _2 };",
     "_51 = no_retag copy ((*_1).3: &{closure@crates/bald-output/src/lib.rs:243:20: 243:65});",
     "_52 = no_retag copy ((*_1).4: &{closure@crates/bald-output/src/lib.rs:273:19: 273:64});",
     "_27 = {closure@crates/bald-output/src/lib.rs:330:17: 330:22} { dyn_side: copy _51, par: copy _2, eh_side: copy _52 };",
     "_22 = serial_with::<ImageMut<'_>, Result<(), anyhow::Error>, (Result<bald_output_plt::RelAddends, anyhow::Error>, Result<(), anyhow::Error>), {closure@crates/bald-output/src/lib.rs:329:17: 329:22}, {closure@crates/bald-output/src/lib.rs:330:17: 330:22}>(copy _24, move _26, move _27) -> [return: " ++ z ++ ", unwind continue];"]
  | .parJoin =>
    ["_53 = no_retag copy ((*_1).3: &{closure@crates/bald-output/src/lib.rs:243:20: 243:65});",
     "_30 = &_28;",
     "_29 = {closure@crates/bald-output/src/lib.rs:336:33: 336:54} { dyn_side: copy _53, view: move _30 };",
     "_54 = no_retag copy ((*_1).4: &{closure@crates/bald-output/src/lib.rs:273:19: 273:64});",
     "_32 = &_28;",
     "_31 = {closure@crates/bald-output/src/lib.rs:341:32: 341:53} { eh_side: copy _54, view: move _32 };",
     "_55 = no_retag copy ((*_1).1: &{closure@crates/bald-output/src/lib.rs:276:24: 276:69});",
     "_34 = &_28;",
     "_33 = {closure@crates/bald-output/src/lib.rs:347:17: 347:22} { content_side: copy _55, view: move _34 };",
     "_36 = &_4;",
     "_37 = &_31;",
     "_38 = &_10;",
     "_39 = &_29;",
     "_35 = {closure@crates/bald-output/src/lib.rs:352:17: 352:22} { dynamic: move _36, write_unwind: move _37, unwind: move _38, write_dynamic: move _39 };",
     "_22 = Par::join::<Result<(), anyhow::Error>, (Result<bald_output_plt::RelAddends, anyhow::Error>, Result<(), anyhow::Error>), {closure@crates/bald-output/src/lib.rs:347:17: 347:22}, {closure@crates/bald-output/src/lib.rs:352:17: 352:22}>(copy _2, move _33, move _35) -> [return: " ++ z ++ ", unwind continue];"]
  | .ret =>
    ["return;"]

/-- Projections from the captured Layout, in MIR field order (4.0,
3.16, 3.11, 3.9). No inference from architecture or link kind. -/
structure Fields (D F S : Type) where
  info : Option D
  ifunc_sections : Option F
  interp_phdr : Option S
  eh_sec : Option S

/-- Boundary of ordinary returning calls. Image is the exclusive handle
produced from the slice. The callback returns its post-borrow bytes even
on Err. Addends denotes the actual RelAddends, not a success flag. -/
structure CallsAt (Par Image E A : Type) where
  new : ByteArray → Image
  content_side : Par → Image → Except E Unit × ByteArray
  default18 : Unit → A

abbrev Pair (E A : Type) := (Except E Unit × Except E A) × ByteArray

inductive Exit (E A : Type) where
  | returned (value : Pair E A)
  | serialWith
  | parJoin

private structure Locals (Image E A : Type) where
  r4 : Bool := false
  r5 : Bool := false
  r7 : Bool := false
  r10 : Bool := false
  r16 : Option Image := none
  r13 : Option (Except E Unit × ByteArray) := none
  r18 : Option A := none
  r0 : Option (Pair E A) := none
  trace : List Block := []

variable {D F S Par Image E A : Type}

/-- Execute normal edges. None is a stuck or incomplete traversal, distinct
from a returned Rust error. The trace records each visited opcode, including
every call. Registers dead before the next terminator are inlined. -/
private def walk (m : Fields D F S) (serial : Bool) (c : CallsAt Par Image E A)
    (par : Par) (slice : ByteArray) : Nat → Nat → Locals Image E A →
      Option (List Block × Exit E A)
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let n ← code pc
    let t := {s with trace := s.trace ++ [n.op]}
    let next := walk m serial c par slice fuel
    let branch := fun b : Bool => next (if b then n.other else n.zero) t
    match n.op with
    | .info => next n.zero {t with r5 := m.info.isSome}
    | .test5 => branch t.r5
    | .ifunc => next n.zero {t with r7 := m.ifunc_sections.isSome}
    | .test7 => branch t.r7
    | .setTrue => next n.zero {t with r4 := true}
    | .interp => next n.zero {t with r4 := m.interp_phdr.isSome}
    | .eh => next n.zero {t with r10 := m.eh_sec.isSome}
    | .copy4Test12 => branch t.r4
    | .test10 => branch t.r10
    | .new16 => next n.zero {t with r16 := some (c.new slice)}
    | .call13 =>
      let handle ← t.r16
      next n.zero {t with r13 := some (c.content_side par handle)}
    | .default18 => next n.zero {t with r18 := some (c.default18 ())}
    | .pair0 =>
      let (result, bytes) ← t.r13
      let addends ← t.r18
      next n.zero {t with r0 := some ((result, .ok addends), bytes)}
    | .ret => return (t.trace, .returned (← t.r0))
    | .serialTest => branch serial
    | .new25 | .shared28 => next n.zero t
    | .serialWith => return (t.trace, .serialWith)
    | .parJoin => return (t.trace, .parJoin)

def execute (m : Fields D F S) (serial : Bool) (c : CallsAt Par Image E A)
    (par : Par) (slice : ByteArray) :=
  walk m serial c par slice 16 0 {}

def shortcut : List Block :=
  [.info,.test5,.ifunc,.test7,.interp,.eh,.copy4Test12,.test10,
   .new16,.call13,.default18,.pair0,.ret]

variable (m : Fields D F S) (serial : Bool) (c : CallsAt Par Image E A)
  (par : Par) (slice : ByteArray)

theorem write_sections (info : m.info = none) (ifunc : m.ifunc_sections = none)
    (interp : m.interp_phdr = none) (eh : m.eh_sec = none) :
    execute m serial c par slice =
      some (shortcut, .returned (( (c.content_side par (c.new slice)).1, .ok (c.default18 ())),
        (c.content_side par (c.new slice)).2)) := by
  cases m
  simp only at info ifunc interp eh
  subst_vars
  rfl

/-- Each individual presence suffices, including interp without info.
Neither cut grants any callback result or any store information. -/
theorem otherArm (present : m.info ≠ none ∨ m.ifunc_sections ≠ none ∨
    m.interp_phdr ≠ none ∨ m.eh_sec ≠ none) :
    (execute m serial c par slice).map Prod.snd =
      some (if serial then .serialWith else .parJoin) := by
  rcases m with ⟨_|d, _|f, _|i, _|h⟩ <;> cases serial <;> first | rfl | simp at present

#print axioms write_sections
#print axioms otherArm
end LinkReference.Equivalence.DriverProductionObserve.WriterShortcut

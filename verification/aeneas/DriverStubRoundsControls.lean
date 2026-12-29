import DriverStubRoundsSlots
import DriverStubRouteSource
import StubReachCases

/-! Run from the checkout. These source checks cover the specialized side
operation in addition to DriverStubRouteSource's dispatch checks. -/
open Aeneas Aeneas.Std DriverStubRounds StubReachCases
namespace DriverStubRoundsControls

#guard (include_str "../../crates/bald-elf-types/src/lib.rs").contains r#"    pub const fn big_endian(self) -> bool {
        matches!(self, Arch::S390x | Arch::Sparc64 | Arch::M68k | Arch::Ppc64V1 | Arch::Ppc64Be | Arch::Ppc32)
            || matches!(self, Arch::Aarch64Be | Arch::ArmBe | Arch::Sh4Be)
            || matches!(self, Arch::Riscv64Be | Arch::Riscv32Be)
    }"#

#guard (include_str "../../crates/bald-output-synthetic/src/lib.rs").contains r#"        let slot_off = (igot.offset + i as u64 * word).get() as usize;
        let word = word.min(layout.arch.got_entry_size());
        let big = layout.arch.big_endian();
        if !layout.unapplied {
            bald_elf_byteorder::write(out, slot_off, word as usize, big, resolver);
        }
        if let Some(rela_sec) = sections.rela_iplt {"#

#guard (include_str "../../crates/bald-elf-byteorder/src/lib.rs").contains r#"    let field = &mut bytes[at..at + width];
    let le = value.to_le_bytes();
    field.copy_from_slice(&le[..width]);
    if big {
        field.reverse();
    }
}"#

private def layout (landing ibt : Bool) : Layout :=
  ⟨{ area 0x1000#u64 32#u64 with offset := 2#u64 },
   { area 0x3000#u64 16#u64 with offset := 34#u64 },
   true, true, true, ibt, landing, true, [true, true]⟩

private def rs := [0x0807060504030201#u64, 0x2211#u64]
private def out := Slice.from (List.replicate 51 99#u8) (by scalar_tac)

private def observed (checked landing ibt unapplied : Bool) : List Nat :=
  let x := layout landing ibt
  match run checked x rs (slots checked unapplied x.words.offset rs) out with
  | none => []
  | some v =>
    match v.match with
    | .ok t => DriverIpltEmit.view t
    | _ => []

#guard (observed true false false false).take 8 == [99,99,255,37,250,31,0,0]
#guard ((observed true true false false).drop 18).take 10 == [243,15,30,250,255,37,238,31,0,0]
#guard observed false false true false == observed true true false false
#guard (observed false false true false).drop 34 == [1,2,3,4,5,6,7,8,17,34,0,0,0,0,0,0,99]
#guard (observed true false true true).drop 34 == List.replicate 17 99

-- Reach is tested before enumeration, even for an empty resolver list.
#guard (run true { layout false false with words := area 0x80001000#u64 8#u64 }
  [] (fun _ => Result.ok) out).isNone

-- A failed second copy never reaches the diverging second side operation.
private def short : Bool :=
  let buf := Slice.from (List.replicate 33 0#u8) (by scalar_tac)
  match run true (layout false false) rs (fun i s => if i = 0 then Result.ok s else Result.div) buf with
  | none => false
  | some v =>
    match v.match with
    | .vis (.fail _) _ => true
    | _ => false

#guard short

-- With enough room the same second side operation is reached.
#guard match run true (layout false false) rs (fun i s => if i = 0 then Result.ok s else Result.div) out with
  | some v => match v.match with | .div => true | _ => false
  | none => false
end DriverStubRoundsControls

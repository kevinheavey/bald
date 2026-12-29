import DriverStubRoute

/-! Run from the checkout with DriverStubRoute on LEAN_PATH. Check the
production sites on every elaboration. This is a source correspondence
test, not a Rust parser or a proof of the effect of ImageMut indexing. -/
namespace DriverStubRoute.Source

private def writer := include_str "../../crates/bald-output-synthetic/src/lib.rs"
private def caller := include_str "../../crates/bald-output-content/src/lib.rs"
private def layout := include_str "../../crates/bald-layout-dyn-got/src/lib.rs"
private def arch := include_str "../../crates/bald-elf-types/src/lib.rs"

def condition : Guard → String
  | .arch name => "layout.arch == Arch::" ++ name
  | .riscv => "layout.arch.is_riscv()"
  | .loongarch => "layout.arch.is_loongarch()"
  | .aarch64 => "layout.arch.is_aarch64()"
  | .thumb => "layout.arch.is_arm() && layout.arm_thumb"
  | .arm => "layout.arch.is_arm()"
  | .anyCaller => "every || any_caller.get(i) == Some(&true)"
  | .retpoline => "sections.tail == IpltTail::Retpoline"

/-- Strip line comments and blank lines. Retain indentation to distinguish
the dispatch chain from control inside the skipped architecture bodies. -/
def lines (s : String) : List String :=
  (s.splitOn "\n").filterMap fun line =>
    let code := ((line.splitOn "//").headD "").trimAsciiEnd.toString
    if code.isEmpty then none else some code

#guard layout.contains r#"    let tail = if arch == Arch::X86 && pic && !iplt.canonical.is_empty() {
        IpltTail::AnyCaller(retpoline)
    } else if retpoline && arch.is_x86_family() {
        IpltTail::Retpoline
    } else {
        IpltTail::None
    };"#

#guard layout.contains r#"    Some(IfuncSections {
        iplt: iplt_section,
        igot: igot_section,
        rela_iplt,
        in_rela_dyn: routing.in_rela_dyn,
        tail,
        ibt: ibt && matches!(arch, Arch::X86_64 | Arch::X32 | Arch::X86),
        pac: pac && arch.is_aarch64(),
    })"#

#guard caller.contains r#"            iplt: layout.synthetic.ifunc_sections.map(|sections| IpltLayout {
                arm_thumb: layout.metadata.arm_thumb(layout.target.arch),
                ppc64_power10_stubs: layout.target.ppc64_power10_stubs,
                arch: layout.target.arch,
                outsecs: &layout.sections.outsecs,
                sections,
                resolvers: &layout.synthetic.iplt_resolvers,
                table: &layout.synthetic.iplt,
                pic: layout.image.pie || layout.dynamic.shared,
                got_base: if layout.target.arch.is_ppc64() {
                    layout.synthetic.ppc64_toc.wrapping_sub(0x8000)
                } else {
                    layout.synthetic.got_base
                },
                ibt: layout.metadata.landing_pads || sections.ibt,
                unapplied: !apply_dynamic_relocs && (sections.rela_iplt.is_some() || layout.dynamic.info.is_some()),
            }),"#

#guard writer.contains r#"        let (stub_area, slot_area) = (&iplt.outsecs[iplt.sections.iplt], &iplt.outsecs[iplt.sections.igot]);
        // x86-64 stubs jump through a disp32, aarch64 ones load with ADRP:
        // a script can put the slots out of either's reach (GNU ld refuses
        // x86-64's: "PC-relative offset overflow in PLT entry").
        let reaches = if iplt.arch.is_x86_64() {
            bald_output_plt::reach::disp32(stub_area, slot_area)
        } else if matches!(iplt.arch, Arch::Aarch64 | Arch::Aarch64Be) {
            bald_output_plt::reach::adrp(stub_area, slot_area)
        } else {
            true
        };
        if !reaches {
            return Err(bald_error::unsupported(format!(
                "PC-relative offset overflow: the .iplt at {stubs:#x} cannot reach its slots at {slots:#x}"
            )));
        }
        write_iplt(par, out, iplt)?;"#

#guard arch.contains r#"    pub const fn is_x86_64(self) -> bool {
        matches!(self, Arch::X86_64 | Arch::X32)
    }"#

#guard arch.contains r#"    pub const fn is_x86_family(self) -> bool {
        matches!(self, Arch::X86) || self.is_x86_64()
    }"#

#guard arch.contains r#"    pub const fn is_riscv(self) -> bool {
        matches!(self, Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be)
    }"#

#guard arch.contains r#"    pub const fn is_loongarch(self) -> bool {
        matches!(self, Arch::LoongArch64 | Arch::LoongArch32)
    }"#

#guard arch.contains r#"    pub const fn is_aarch64(self) -> bool {
        matches!(self, Arch::Aarch64 | Arch::Aarch64Be)
    }"#

#guard arch.contains r#"    pub const fn is_arm(self) -> bool {
        matches!(self, Arch::Arm | Arch::ArmBe)
    }"#

#guard arch.contains r#"    pub const fn is_32bit(self) -> bool {
        matches!(self, Arch::X86 | Arch::Riscv32 | Arch::Arm | Arch::Sh4 | Arch::LoongArch32 | Arch::M68k)
            || matches!(self, Arch::Riscv32Be | Arch::ArmBe | Arch::Sh4Be | Arch::Ppc32 | Arch::X32)
    }"#

#guard arch.contains r#"    pub const fn word_size(self) -> u64 {
        if self.is_32bit() { 4 } else { 8 }
    }"#

#guard arch.contains r#"    pub const fn got_entry_size(self) -> u64 {
        if matches!(self, Arch::X32) { 8 } else { self.word_size() }
    }"#

private def prologue := r#"fn write_iplt(par: &bald_par::Par, out: &mut ImageMut<'_>, layout: IpltLayout<'_>) -> Result<(), Elf32RangeError> {
    let sections = layout.sections;
    let iplt = &layout.outsecs[sections.iplt];
    let igot = &layout.outsecs[sections.igot];
    let stride = if layout.arch == Arch::Ppc32 {
        bald_elf_ppc32::PLT_ENTRY_SIZE
    } else if sections.pac {
        24
    } else {
        16
    };
    let every = sections.tail == IpltTail::AnyCaller(true);
    let some = sections.tail == IpltTail::AnyCaller(false);
    let any_caller = if some { layout.table.address_taken() } else { Vec::new() };
    let word = match layout.arch {
        Arch::Ppc64V1 => bald_elf_ppc64::V1_DESCRIPTOR,
        _ => layout.arch.got_entry_size(),
    };
    let slots = Igot { address: igot.addr, word };
    for (i, &resolver) in layout.resolvers.iter().enumerate() {
        let stub_addr = iplt.addr + i as u64 * stride;
        let slot_addr = slots.slot(i);
        let stub = (iplt.offset + i as u64 * stride).get() as usize;"#

private def finalArm := r#"        } else {
            out[stub..stub + 16].copy_from_slice(&x86_64_iplt_jump(layout.ibt, stub_addr, slot_addr));
        }"#

def matchesSite (src : String) : Bool := Id.run do
  let [_, body] := src.splitOn "fn write_iplt(" | return false
  let [stub, _] := body.splitOn "        let slot_off =" | return false
  let actual := lines ("fn write_iplt(" ++ stub)
  let head := lines prologue
  let tail := lines finalArm
  let branches := (actual.take (actual.length - tail.length)).drop head.length
  let tests := branches.filter fun l => !l.startsWith "            "
  let expected := guards.zipIdx.map fun (g,i) =>
    (if i == 0 then "        if " else "        } else if ") ++ condition g ++ " {"
  return actual.take head.length == head && actual.drop (actual.length - tail.length) == tail &&
    tests == expected

#guard matchesSite writer
#guard !matchesSite (writer.replace "layout.arch == Arch::X86 {" "layout.arch == Arch::X86_64 {")
#guard !matchesSite (writer.replace "layout.ibt, stub_addr, slot_addr" "layout.ibt, slot_addr, stub_addr")
#guard !matchesSite (writer.replace "slots.slot(i)" "slots.slot(0)")

-- Pin the other end of the projection, including the index conversion
-- and the order of the two binds. This does not elaborate Aeneas.
#guard (include_str "DriverIpltEmitSlice.lean").contains r#"def rounds (checked : Bool) (a : Areas) (side : Nat → Slice Std.U8 → Result (Slice Std.U8))
    (out : Slice Std.U8) : Nat → Result (Slice Std.U8)
  | 0 => ok out
  | i+1 => do
    let before ← rounds checked a side out i
    if hi : i < 2^System.Platform.numBits then
      let after ← writeStub checked a before (Std.Usize.ofNatCore i hi)
      side i after
    else fail .panic"#

private def sample : Inputs Nat :=
  ⟨7, 3, true, true, true, false, true, true, [true, true]⟩

#guard project (· > ·) sample false [77, 77] (fun c cs => cs ++ [c]) [] ==
  some [⟨7, 3, true, 16, 8, 0⟩, ⟨7, 3, true, 16, 8, 1⟩]
#guard project (· < ·) sample false ([] : List Nat) (fun _ n => n+1) 0 == none
#guard project (· > ·) sample true [0] (fun _ n => n+1) 0 == none
#guard site { sample with landing := false, ibt := true } false 0 ==
  some ⟨7, 3, true, 16, 8, 0⟩
#guard site { sample with landing := false } false 0 == some ⟨7, 3, false, 16, 8, 0⟩

end DriverStubRoute.Source

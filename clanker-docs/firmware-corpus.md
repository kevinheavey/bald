# Firmware corpus

Real embedded projects, linked by Bald and by the linker each project uses,
on 2026-12-24. Every link of a build went through
`scripts/difftest-firmware-ld.py`, which compares section and load addresses,
symbols, loaded bytes, exit status and `--print-memory-usage`, and lets the
build go on with Bald's image. GNU mode was compared with GNU ld 2.42, 2.44
and the Zephyr SDK's 2.38, LLD mode with rust-lld 23.1.5 and ld.lld 18.

The builds ran without credentials in the environment. Projects were at their
then-current release or main branch.

## Covered

| Project | Targets | Links | Ran in QEMU |
|---|---|---|---|
| Zephyr 4.3 samples and tests, GCC (39 configurations) and Clang with LLD (3) | Cortex-M0/M3/M33/M4, A9, R5, A53, RV32, RV64 | about 147 | 24 tests pass, 6 samples work; 6 stop as the reference image does |
| cortex-m-rt, defmt, flip-link, cortex-m test suite | thumbv6m, v7m, v7em, v8m.main | about 500 | same as with rust-lld |
| riscv-rt | RV32, RV64 | 37 | same |
| embassy (nRF52840, RP2040, STM32H7, RISC-V, boot applications) | thumb, RV64 | 338 | no |
| esp-hal | ESP32-C2, C3, C5, C6, H2, P4 | 13 | no |
| Pico SDK examples | RP2040 | 67 | no |
| OpenSBI | RV32, RV64 | 18 | boots its test payload |
| FreeRTOS demos | Cortex-M3, RV32, RV64 | 12 | MPS2 and RISC-V virt exchange messages |
| RIOT | Cortex-M0 to M33 | 18 | 6 microbit applications boot |
| U-Boot (with SPL and EFI applications) | ARM, AArch64, RV64, m68k | 84 | ARM and AArch64 reach the prompt, `ut lib` passes |
| picolibc test suite | Cortex-M3, RV32 | 806 | 921 pass, 1 fails, not because of the link |
| newlib without a script, C and C++ | ARM | few | exceptions work |

Of the Zephyr tests, `llext` on `mps2/an385` faults in `test_inter_ext`; so
does a build that only GNU ld linked.

## Run again after the fixes

Most of the links in the table ran before the fixes below. On 2026-12-24 and
25 all of the projects were built again, about 2,000 outputs, with Bald at
fbc486ada39cab878ba1870315e866ea48edd384. The later part of the Zephyr
configurations also had the fix for padding counted twice. That fix and the two
for `-r` and `()` came from this run, and only the cases that showed them ran
again with all three.

Outside these three faults no link compared worse than before, and 73 came
closer to the reference. The images behaved as in the table: picolibc's 921
passes and one failure, the FreeRTOS, RIOT, OpenSBI and Rust programs, and
U-Boot at the prompt on ARM and AArch64, now also on RV64. In Zephyr 23
configurations reported success.

The comparison has two blind spots:

- Zephyr writes the interrupt table of the final link from addresses in the
  first. A reference made by relinking only the final step with GNU ld takes
  that table from Bald's first link, so on RISC-V, where relaxation moves the
  code, the reference image crashes or hangs and Bald's does not. A fair
  reference is a build that only GNU ld linked.
- It hardly looks inside `-r` outputs, so it passed the extension files that
  the loader refused.

## Faults found

All but the last one are fixed, with tests in `elf_arch_backends/firmware_layouts.rs`
unless another is named.

- `KEEP` in `/DISCARD/` was no `--gc-sections` root. Zephyr's final link lost
  interrupt handlers, and RISC-V images died at boot
  (`elf_linker_script_semantics::gc_keeps_what_a_kept_discarded_section_refers_to`).
- `arm-none-eabi-g++ -B DIR -fuse-ld=bfd` was taken for Linux, and the first
  C++ exception crashed.
- A length assigned inside an output section (Zephyr's `_image_ram_size`)
  had the section's address added
  (`elf_script_layouts::…::gnu_length_from_a_top_level_dot_symbol_is_a_length_inside_a_section`).
- An empty `.gnu.sgstubs > FLASH` after `.data`, as in every cortex-m-rt
  link, merged the LOAD segments of the flash: gaps became file bytes and
  read-only data executable.
- `.ARM.exidx` kept up to one redundant row for each function (1,456 of 25 KB
  in a FreeRTOS demo), and tight regions overflowed.
- The default bare-metal ARM layout left `__bss_start__` unaligned.
- Bare-metal ARM segments had Linux's 64 KiB alignment when a script placed
  them, so headers and padding could load before the code.
- Where a script lists code that runs from RAM before the code in flash, the
  unwind table is laid out twice, and the second time counted a section's
  trailing padding (`. = MAX(., 0x400)`) again. Images grew, and some links
  were refused for overlapping sections. The rerun found this one: the merging
  of `.ARM.exidx` rows above had made the second layout common
  (`padding_counts_once_when_the_unwind_table_is_laid_out_again`).
- `-r` wrote output sections in the order the inputs named them, not grouped by
  kind as GNU ld's default script does. Zephyr's extension loader maps each kind
  as one range, and refused two of its RV32 test extensions
  (`a_relocatable_file_groups_sections_by_kind`).
- `.last_section () :`, which Zephyr's CMake script generator writes, was a
  syntax error in GNU mode; the empty parentheses mean an ordinary section
  (`bald-script-parse/tests/header_grammar.rs`).
- RISC-V and LoongArch relaxation stopped at the end of a script's output
  section, for calls and for `gp`; FreeRTOS on RV64 was 4.6 % larger
  (`riscv_loongarch_relaxation.rs`).
- RV32 calls never became `c.jal`, which cost FreeRTOS 5 % of its flash
  (`riscv_scripted_sections_take_compressed_calls`).
- An RV64 library was no candidate for `-l` in an RV32 link. GNU ld takes it
  and refuses only a member it needs, and U-Boot's EFI applications need none.
- `--orphan-handling` in GNU mode missed `.ARM.attributes` and
  `.riscv.attributes`.
- defmt's `.defmt 1 (INFO)` got an alignment warning in every link
  (`lld_issues_elf_cross_b::an_unloaded_section_may_start_off_its_alignment`).
- In LLD mode `--gc-sections` kept the strings of dropped functions, 1 to 5 KB
  of flash in Clang and Rust debug firmware (`lld_unused_strings.rs`, and
  [why only with `MEMORY`](output-order-policy.md#strings-that-only-dropped-code-used)).
  Clang Zephyr (3 configurations) and Rust images (cortex-m-rt, cortex-m's test
  suite, defmt, riscv-rt) now have LLD's section sizes, but for up to 12 bytes
  of padding where the strings are in another order. Those that QEMU runs behave
  as LLD's do. Embassy and esp-hal were not linked again.
- Open: LLD makes an empty `.gnu.sgstubs` of every ARM link, so orphans can
  land after that description there and before it here.

## Incremental links

`--incremental` leaves spare room in sections, so a firmware image is larger
and has other addresses than one linked without it; where a region is too
small for the room, Bald links the plain layout. In a cortex-m-rt program with
a fixed script no edit was patched in place: each relinked in full, and one
that was checked equalled a link from scratch. So firmware gains nothing from
`--incremental` today, and a release image should be linked without it. A link
of unchanged inputs without the option keeps the plain layout.

## Not covered

NuttX, coreboot, Xtensa, RP2350, the Pico SDK's other binary types, UF2
images, `esp-hal` radio programs, LTO except on nRF52840 and one U-Boot board,
and signed or checksummed images other than RP2040's second-stage loader.
Map files were only read by eye: Bald lists entries in another order, and no
script in these projects read them.

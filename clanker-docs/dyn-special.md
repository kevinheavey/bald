# Function descriptors and executable PLT entries

`Relr.Dynamic.Special.load` takes a root DSO, provider DSOs and a flag
indicating whether the entries are already live. It calls
`Portable.loadWith true` to discover dependencies, check mappings, build
the lookup scope and apply ordinary data relocations. The second pass
binds PowerPC64 ELFv1 and SPARC V9 jump slots against those relocated
images. It checks the PLT layout, rejects overlapping writes and preserves
ordinary relocated words. All PCs include the object's load bias. Each
image's byte store uses its own ELF virtual addresses.

## What Lean proves

* `DynSpecial.lean` proves that publishing a list of big-endian words in
  reverse address order writes the requested values modulo the word width
  and preserves bytes outside the interval. `first_last` proves that
  every proper prefix of the stores preserves the original first word.
* `descriptor_exact` covers all three ELFv1 doublewords in a function
  descriptor. The entry point is published after the auxiliary and TOC
  words. A null result clears all three. An adjustment parameter models
  the provider bias for a foreign descriptor pending relocation. The
  group loader uses already relocated descriptors.
* `resolver_reach` proves that each unbound small stub reaches PLT1.
  `indirect_reach` proves that every large entry's displacement fits
  the signed 13-bit LDX field and its slot fits the table.
* `patch_exact` proves the decoded target for every aligned SPARC address
  and nonwrapping 32-byte entry. The decoder covers both annulled branch
  ranges, the low 32-bit SETHI/JMPL sequence, the signed CALL sequence
  with the two moves of the return address, and both high/low 64-bit
  sequences. A multi-instruction live patch starts four bytes later.
  `small_exact` proves the result on bytes read back after publication
  and preserves the last NOP. `high_exact` proves that the indirect
  displacement plus the runtime CALL PC reaches the target modulo 2⁶⁴.
* `DynSpecialGroup.lean` connects the successful ELF parse and binding
  pass to these effects. `load_exact` exposes the ordinary load result
  for `Portable.loadWith_sound`, preserves image order and proves
  `Bound` for each returned image. This includes the selected symbol
  under `ResolvedWith`, the exact disjoint write plan, a frame outside
  that plan, ordinary word preservation and the destination read from
  final memory for every special relocation. `jobs_exact` and
  `destination_exact` prove the readback and address equations.

The rules follow the glibc implementations in
`sysdeps/powerpc/powerpc64/dl-machine.h`,
`sysdeps/sparc/sparc64/dl-machine.h` and
`sysdeps/sparc/sparc64/dl-plt.h`. The checker expects Bald's zero-addend
ELFv1 entries, 24-byte descriptors and SPARC V9 PLT layout. On SPARC it
checks the small stub instructions and the large stub's six instructions,
initial resolver displacement and negated link-time CALL PC. This is a
model of completed binding. The live flag selects fixup placement.
It does not model interleaved instruction fetch, cache synchronization,
the resolver's assembly trampoline or the rest of the CPU. The
instruction decoder gives the transfer equations for the emitted forms.

## Running the fixtures

With the Lean modules built and the build directory in `LEAN_PATH`, run

```sh
python3 verification/dyn_special.py --linker target/debug/bald-elf
```

The script uses `llvm-mc` with the PowerPC and SPARC backends. Set
`LLVM_MC` to select another binary. It links real DSO pairs and
executables with Bald. Lean checks both binding modes and two provider
biases, malformed sites, relocation types, addends and missing providers.
The ELFv1 function loads its return value through the TOC. Its descriptor
has a nonzero auxiliary sentinel. Lean compares all six SPARC patch
forms byte for byte against independently assembled instruction sequences.
A 32,925-import DSO exercises the last small entry, a complete group of
160 indirect slots and a final single-slot group. The large-table replay
reads the final 162 records directly, follows the provider's SysV hash
chains and checks the resolved instructions and indirect jump equation.
The smaller DSO pairs exercise group symbol lookup.

For a separate live test, add `--qemu-dir DIR --runtime-root ROOT`.
DIR must contain `qemu-ppc64` and `qemu-sparc64`. ROOT must contain
`usr/powerpc64-linux-gnu/lib/ld64.so.1` and
`usr/sparc64-linux-gnu/lib64/ld-linux.so.2`. Each executable must
exit with status 71 in both lazy and eager mode. The ELFv1 caller calls
the same function twice. The large SPARC caller accumulates four
distinct increments at the small/large and full/short boundaries.
These runs test the emitted programs against a real loader and emulator
independently of the Lean model.

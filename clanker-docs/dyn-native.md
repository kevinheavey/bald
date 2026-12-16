# Checking versioned relocations against glibc

[The native test](../verification/dyn_native.py) builds four x86-64
shared objects with GNU as and Bald. A fresh Python process calls
`dlopen` through ctypes with eager binding. The process records the
load biases and link map order with `dlinfo`. It checks each live
word at a site derived from the assembly and section addresses.
The oracle never decodes the relocation rows.

[Lean replay](../verification/DynReplay.lean) gets the root followed by
the other files in a deliberately different order. It checks the scope
and compares the complete set of words with the observations, including
the referring object, site, kind, name, version and addend. It executes
both forward and reverse relocation schedules.

## Twelve binding cases

The root needs two siblings. Both need the same leaf. Each case checks
seven words in the root and three in the right sibling. The root also
loads a value through the GOT and tail-calls a function through the PLT
that adds 100. The fixture compares versioned addresses using `dlvsym`
on the left sibling and the default address using `dlsym` via the root.

| Case | Expected behavior |
| --- | --- |
| GNU, SysV and both hash styles, each in both sibling orders | The earlier sibling wins a weak versus strong tie, even for a reference inside the right sibling. The right sibling wins over a definition in the leaf. An unresolved weak pointer becomes zero. A protected definition stays local via RELATIVE. A function reading the default V2 data returns 109. |
| Packed relative relocation | The protected data pointer in the right sibling moves from RELA to RELR while symbolic RELA rows still use the dependency graph. |
| Dependency cycle | Relinking the leaf to depend on the root preserves the four-object order. |
| Old unversioned consumer | The runtime provider offers V1 at version index 2 and default V2. The old references bind V1 and execution returns 107, even though the default lookup finds V2. |
| Renumbered definitions | Adding V0 to the provider shifts V1 and V2 to indices 3 and 4. The original consumer still binds both correctly. |
| Interposition | A newly exported unversioned definition in the earlier sibling captures both explicit version references. Both point to the same data, and execution returns 145. |
| Provider with no version definitions | The replacement has no DT_VERDEF. Both V1 and V2 bind the plain symbol under glibc 2.41 and the compatibility checker. Strict checking reports the missing version. |

On Ubuntu 24.04, glibc 2.39 can reject the versionless replacement at
the loader's `check_match` assertion. The fixture checks that precise
refusal and replays the compatibility policy using the versioned run's
load biases and the replacement's section addresses. This twelfth
comparison is synthetic on that loader. On glibc 2.41 all twelve
comparisons use live words.

## Fifteen refusals

Two fresh processes confirm that glibc rejects incompatible upgrades.
In one, the left sibling drops V1 while the right sibling starts
providing it. The replay offers the latter address as a candidate.
The named requirement on the left still fails. In the other, a library
upgrade removes a strong definition after the consumer has linked
against it. The unresolved import carries global version index 1.

Nine file mutations target version hashes, record offsets, auxiliary
offsets, an unknown version index, the GNU bloom filter and SysV
buckets. Four manifest mutations change an expected version, change the
scope order, remove the leaf or change a loaded value. Only the checker
receives these malformed cases.

With the Lean modules built and on `LEAN_PATH`, run
`python3 verification/dyn_native.py --linker target/debug/bald-elf`
on glibc Linux x86-64 with GNU binutils and Python 3. The test exercises
the default binding environment. It does not establish a theorem about
glibc, path search or execution of the machine instructions.

# DSO demand and definition precedence

[DynDsoPolicy](../verification/DynDsoPolicy.lean) extends [direct
selection](dyn-select.md) with forced archive roots, COMMON, positional
events and required-symbol diagnostics. The model follows
[bald-dso-selection-policy](../crates/bald-dso-selection-policy/src)
and the [selection walk](../crates/bald-layout-dyn-select/src/selection.rs).

## Which definitions answer a demand?

* A forced archive root requires an archive DSO exporting the name.
  A dynamic definition qualifies. A section definition qualifies only
  when its object comes later. Missing positions fall back separately
  to the file and DSO indices.
* A requested name also has an independent regular demand. A defined
  wrapper suppresses that request. In GNU positional mode the request
  comes before all inputs. In nonpositional mode it requires an
  export and either no global or a dynamic global with a provider.
  The two demand bits can therefore differ. `answer` proves that in
  positional mode an object that defines a requested name also schedules
  that definition, once, at the object's position. As in GNU ld, the DSO
  is then unneeded if the object comes first. If it comes later, `-u x`
  keeps the DSO, although the object still supplies x.
* Unchecked COMMON displacement requires default visibility and
  strong data. TLS, IFUNC, ordinary functions, COMMON and nonempty
  NOBITS definitions cannot displace it. A recorded COMMON history
  can pin the regular demand to a specific dynamic provider.
* `boundary` proves that the regular event loop consumes exactly the
  due prefix. At equal rank a script definition runs first. With strong
  definition tracking enabled, a settled strong definition survives
  every following regular event. A COMMON after a weak definition
  reopens competition, even if a retained DSO has data for it. Only the
  definition in force can displace a COMMON: of the retained DSOs with the
  name, the first, and only until an object defines it.
* `precedence` proves the reason for the first answer and rules out all
  earlier candidates for that name. `ordinary` reduces unpinned regular
  demand to the existing lookup. `physicalWinner` recovers the mapped
  symbol and size field for an ELF-derived candidate.

## Required symbols

The complete list is deferred when a nonrelocatable link needs the
header symbol or a name supplied by a DSO. `requirements` proves exact
reverse order including duplicate missing requests, and characterizes
acceptance under forced output. The automatic linker-defined header
does not satisfy a late requirement. An explicit definition can.
`dynamicRequirement` proves that a dynamic symbol escapes diagnostics
exactly when the check is deferred and a retained library supplies its
name. The retained supplier can differ from the original provider.

## Validation and limits

[The harness](../verification/dyn_dso.py) compiles [a probe](../verification/dyn_dso_probe.rs)
against Cargo libraries. It inserts the two private regular event
functions and the answer closure from the workspace verbatim. The
[Lean replay](../verification/DynDsoReplay.lean) reads a linked provider,
including section types and dynamic symbols. It compares 10,240 rows.

| Rust decisions | Rows |
| --- | ---: |
| Archive and requested roots, duplicate diagnostics and wrapping | 2,560 |
| COMMON and provider history | 256 |
| Answer predicate with absent, matching and different pins | 1,024 |
| Regular events at the same rank and at end of input | 6,144 |
| Deferral, header definitions, retained providers and recovery | 256 |

The 80 shared links vary object order, strong and weak definitions,
COMMON, strong references, missing names and forced requests. GNU
cases include an actual shared object in an indexed archive and
`--require-defined`. LLD cases use a direct shared library. Lean reads
the archive payload, object symbols and DSO exports and checks the
complete DT_NEEDED list. All 44 altered dependency names are rejected.

The general results assume resolved globals, ranks, wrapper status,
history, event order, visibility and available providers. The CLI
projection prepares those inputs for a single competing symbol in one
regular object, an unrelated leading object and a single strong data
provider. The event model uses a fixed retained set between DSO visits.
Multi-library group rescans, wrapper construction, script parsing,
indirect activation, GC and LTO are outside this projection. Native
comparisons exercise actual code on finite inputs. They leave a general
Rust refinement proof open.

With the Lean dependencies compiled, run

```sh
python3 verification/dyn_dso.py --linker target/debug/bald-elf
```

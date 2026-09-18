# Select COMDATs before combined LTO

Replaces the whole-link per-input codegen workaround. Non-`any` collisions and
native/IR collisions now get a selection pass before normal combined full/ThinLTO.
Ordinary `any` groups and uncontested IR groups do not need selection objects.

1. Generate selection objects only for inputs participating in dependent groups.
   Use the requested optimization/codegen settings and normal ThinLTO caching.
2. Call Bald's existing COFF selector with those objects and native contributions,
   comparing actual emitted section sizes/contents and selecting entire groups.
3. Remove rejected IR definitions, aliases and private associates before merging
   or importing. Merely setting prevailing flags does not ensure that losing
   bodies are unavailable to optimization. Rebuild affected ThinLTO summaries
   and hashes with LLVM's existing utilities.
4. Run the normal combined full/ThinLTO pipeline with selected groups available
   for cross-module optimization. Keep native section decisions fixed so changes
   in optimized size cannot change the winner after calls have been optimized.
5. Recompute if code generation pulls in further native or IR archive members.

Native COMDAT links require the matching helper even with just one IR input:
a native object can still compete with that input's groups.

The selection callback uses borrowed C structs and a callback sink. No JSON,
subprocess, versioned entry point, new external dependency, or alternate user mode.
The cost is an extra code-generation pass for participating inputs (plus rewriting
inputs with discarded groups); it no longer disables cross-module optimization.

Validation uses generated x64 machine code as well as symbol/section results:

- Full and ThinLTO fold calls across inputs to `mov eax,42; ret` with dependent
  COMDATs present.
- A selected IR function shrinks below a native competitor, yet remains selected
  and inlines into its caller (`mov eax,43; ret`). Cold/warm cache results agree.
- Reversing the size ordering retains the native winner and a call to its body;
  rejected IR bodies cannot be inlined.
- Private associates and aliases in rejected groups are unavailable.
- A backend-introduced `memcpy` reference extracts a native archive member that
  changes the winner; LTO must be rerun with that choice.
- The existing selection matrix covers full/Thin/mixed mode pairs, size/content
  errors, duplicate errors, associations, function leaders and failed-output
  preservation, with native LLD comparison where its selector supports the case.

Results: all 72 COMDAT cases and the existing native LTO regression pass with
LLVM 18, as do all 25 WebAssembly LTO tests. LLVM 18/22 helpers build; LLVM 22's
metadata/full/Thin repeated-call integration passes. That local LLVM 22 SDK has
only the WebAssembly target, so native codegen was tested with LLVM 18. Focused
Rust tests, clippy with warnings denied, release builds of both linkers, Windows
cross-target checks, and the 1,000-line crate check pass (350 first-party crates).

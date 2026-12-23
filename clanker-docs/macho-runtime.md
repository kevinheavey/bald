# Runtime tables of Mach-O images

[MachoLinkRuntime](../verification/MachoLinkRuntime.lean) reads the tables of
a finished image that the kernel, dyld, the unwinder and debuggers use. It
uses only the bytes of the file and the list of pointers that dyld fills in.
`check` returns the contents with a proof of `Contents.Valid`, so there is no
way to accept an image without one.

| Table | An accepted image has |
| --- | --- |
| `__unwind_info`, `__eh_frame` | Rows that libunwind's own bisections and scans find from every address in them: `Contents.Valid.unwinds` |
| Thread-locals | Descriptors that dyld can prepare, whose variables are inside a template that dyld copies whole and aligned |
| LC_FUNCTION_STARTS | Increasing addresses of instructions or ends of code sections, with every function that has an unwind row |
| LC_CODE_SIGNATURE | The right SHA-256 hash for each page before the signature, and nothing after it: `Contents.Valid.admits` |

## Unwinding

`Frames.read` ends at a zero length, so zeros between two objects' parts of
`__eh_frame` would hide the later ones. `MachoLinkRuntimePadding` proves that a CIE
without functions, or a longer last record, can cover them without changing any
frame but for added `DW_CFA_nop`s.

`Tables.find` is the specification. It follows
`UnwindCursor::setInfoBasedOnIPRegister` in LLVM's libunwind. It bisects the
pages of `__unwind_info`, then the rows of one page. A row can defer to a frame
in `__eh_frame`, starting at an offset in the row. Without `__unwind_info`, the
frames are scanned from the start.

The check also requires that:

- a personality function's pointer leads to a function, and an exception table
  is stored data;
- each frame lies within one row that has the same handler and table;
- frames that overlap are equal, including their unwind programs.

A function can share the row of the function before it if both unwind alike and
neither handles exceptions.

A row has 24 bits for the offset of its frame. For frames beyond the first
16 MiB of `__eh_frame`, linkers write zero, which makes libunwind search every
frame for the address. Neighbouring functions then have equal rows, and linkers
keep only the first. The checker reports a row for each of their frames.

## Spare thread-local descriptors

Bald keeps room for new descriptors, and a patch leaves the old bytes when a
variable is deleted. dyld is not told to fill these in, and prepares them
anyway without harm. The check skips them, but rejects one that a symbol names.

## Limits

- The checker sees only the image. It cannot tell whether an encoding or an
  unwind program is the one from the object file. It reports both, and the
  test compares them with the objects.
- It does not interpret unwind programs or read the contents of exception tables.
- `MachoLinkRuntimeMain` takes the pointers from the reader of the
  [image checker](macho-image-check.md). It does not run that check. `Contents.view` fills in this checker's fields of the shared `View`.
- An unsigned image is accepted unless `--signed` is given. The kernel refuses
  one on arm64.
- `__unwind_info` rows have no end in `View.unwind`. `Compact.Row` has one.

## Test

`verification/macho_link_runtime.py` links C++, assembly and Rust programs with
LLD and Bald, and has Bald patch one through five versions. It compares each
report with LLVM's tools, hashlib and the input objects. It then damages each
table, signs the image again and expects the right complaint. Run it with
`scripts/check-lean-formats.py --format macho`.

On 2026-12-22 the checker also accepted all 318 images of the
[program corpus](macho-programs.md), and 30 histories of 25
random edits that Bald patched or linked again.

[Large programs](macho-apps.md) are checked separately. The frame of each
unwind row is found by bisection, so that a debug build of rust-analyzer
(192 MiB) takes under a minute.

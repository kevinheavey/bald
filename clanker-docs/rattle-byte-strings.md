# Rattle byte-string handoff

The work on `research/rattle-byte-strings` started from `43592c18da` on
`research/rattle-feasibility`. The integration update to `8f72101d0c`
keeps the byte metadata layer after the new scalar and array layers.
The merge of `2e9bad6351` also brings in the named view and dispatch checks.
The target is x86-64 Linux, Rust 1.100.0,
Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56` and Bazel 9.3.1.
Cargo selected `bstr 1.13.1` with `alloc` and `std`. The original Bald
crates, manifests, lockfile, registry sources and stock Rattle sources stay
unchanged. All commands below run from `scripts/rattle/translator`.

## Results at a glance

Stock Rattle accepts the complete release selection of `bstr` through
MIR. This includes the actual optimized scanners. No translation in
this experiment replaces a dependency or changes its selected features.
The full package has no strict verdict. Two production proof diagnostics
remain in its optimized ASCII path. The latest standalone probe
for this stage generated
`//bald_translated/acf1f6103d1994bb1fed3d8a5268119ce64f87d82426bfa39703d7e08c1bbcde/bstr`.
The separate memchr label is
`//bald_translated/40bced9f1187c5373dbb234761c0f688b335f46fc9eee395bbef808874717404/memchr`.

| Selection | Passed stock MIR | Other outcomes |
| --- | ---: | --- |
| `bstr@1.13.1` and its selected dependency | 2 of 2 | Both automatic |
| Symbol pattern closure from `bald` | 7 of 8 | One partial binding for `libc` |
| Eight requested symbol, version, COFF and PE libraries with dependencies | 64 of 65 | 19 unchanged, 45 automatic and one partial binding |
| Historical sole-blocker cohort | 51 of 52 | One generation failure in `bald-posix-glob` |
| Same cohort including dependencies | 160 of 162 | 39 unchanged, 121 automatic, one generation failure and one partial binding |

The first row and the strict build use the insertion projection in
`bf339db020`. The downstream rows are completed release runs from
earlier checkpoints. The last two rows count the same experiment.
The failure is the
qualified MIR comparison for `libc::FNM_PERIOD` at the call to
`bald_locale_fnmatch::matches`. The qualification pass reported
`test=false`, line 239. No packages were blocked behind that failure.
The run exits nonzero. Keep the guard in place and coordinate with the
Linux binding work. The other 1,031-package survey figure counts
reverse dependencies including the executable. It measures exposure,
without establishing MIR acceptance for those packages.

The separate Rust application builds used the same 1,556 release
units. Of 223 paired linker cases, 151 succeeded and 72 returned errors.
Both programs ran twice. Their exit status, diagnostics and 195 output
files agreed. These are Rust programs. The Rattle comparisons with
release libraries use an unproved executable linked with a native Rust
CPU detector. The isolated strict verdicts below cover smaller units.

For a short reproduction, run the standalone probe below, then
the selected insertion check. The second command uses an isolated
library so it can check the proof and its three negative controls
independently of the SIMD and foreign dependencies.

```sh
./run probe bstr@1.13.1 --release
cargo test --locked byte_machine::valid_text::tests::transfer::insertion::strict_insertions -- --ignored --exact --nocapture
```

See [release selection](#reproduce-the-release-selection) for the
downstream commands and [handoff order](#handoff-order) for the
open work.

## What changed

The starting failure on `./run reach bald bald-symbol-pattern --release`
was the public unsized byte wrapper. The earlier private experiment could
transfer a boxed slice but had no consumer-side representation for a public
`&BStr`. The new rules apply to a family of types identified in both Rust
compiler configurations. None selects a crate by package name.

* [Compiler evidence](../scripts/rattle/translator/compiler/byte_strings.rs)
  includes nominal uses, adjusted receiver types, selected trait methods,
  macro definitions and their expanded implementations. Source spans in
  the original crate authorize edits. Unsupported shapes and conflicting
  evidence stop the pass. The [synthetic tests](../scripts/rattle/translator/src/slice_owner/exported/tests.rs)
  use a separate type called `Packet` and a renamed dependency.
* The [provider](../scripts/rattle/translator/src/slice_owner/exported.rs)
  keeps the constructor namespace. A shared value contains `&'a [u8]`, an
  exclusive value contains `&'a mut [u8]` and the owning value contains
  `Box<[u8]>`. The Rust layout checks give 16 bytes and alignment 8 for
  each carrier. A box moves its original allocation. The vector owner
  keeps its separate `Vec<u8>`. The [vector checks](../scripts/rattle/translator/src/slice_owner/exported/vector.rs)
  also guard the conversions used by copy-on-write storage and borrowed
  key lookups.
* The [trait pass](../scripts/rattle/translator/src/slice_owner/exported/traits.rs)
  retains the original `to_owned` body. The shared value is copyable, so
  Rust's blanket `ToOwned` would select a different operation. For the
  inherited `clone_into` the observer requires a call to the trait's
  `to_owned`, a drop of the previous destination and installation of the
  result on both normal return and cleanup. The generated assignment
  uses that ordering. An override fails the check. The client observer
  keeps the original method selection on an explicitly dereferenced
  box, a `Cow`, or a subscript. It checks the type of the place and the
  trait's `Self` argument before borrowing it. Custom dereferences can
  have other effects and are rejected.
* The [comparison pass](../scripts/rattle/translator/src/slice_owner/exported/comparisons.rs)
  checks the two directions of each macro invocation, operand types and
  resolved byte conversions. It rejects different implementations that
  collapse onto one pair of types. The complete selected provider recorded
  43 comparison invocations and 59 direct trait implementations. Bare
  `str` and `[u8]` can be compared with the vector owner without any
  mention of the view. Both the borrowed and bare pairs must come from
  the same macro in both directions. Equality can also mix shared and
  exclusive references. Ordering requires the same kind of reference.
  Stock Rattle cannot infer bare `[u8]` as both trait parameters. The
  observer identifies direct calls on slices, including those in the
  vector owner's comparison with itself. Both arguments must be
  `&[u8]` before and after adjustment. An extra borrow of each operand
  uses the reference implementation of the same trait. For macros a
  new arm keeps the original tokens, with those same argument edits.
  It also gives the intermediate `Cow` borrow a name so that the
  reference lives through comparison. Only the checked invocations
  select this arm. The previous arm stays available to other callers.
  In the other direction the dialect can strip an array reference from
  the right side of an operator. For an exclusive view on the left the
  consumer pass spells out the original trait operation and borrows
  both operands once. A counted operand checks that property.
* The [byte call observer](../scripts/rattle/translator/compiler/byte_calls.rs)
  verifies an immediate comparison with the result of the standard
  `String::as_mut_str`. Rattle lacks `&mut str`. The temporary value
  holds the exclusive borrow of that same `String` until the comparison
  finishes. Its byte projection uses the original UTF-8 storage. A
  method on a different type, a custom dereference, a subrange or a
  loan stored for later use cannot authorize this rewrite. This does
  not provide a general mutable string type or a public ABI for one.
* The [macro guard](../scripts/rattle/translator/src/slice_owner/exported/macros.rs)
  checks the compiler's expansion identity before editing an argument.
  It follows the two temporary bindings in a standard equality assertion
  and saves rustc's original panic text for a single-condition assertion.
  A macro that matches or stringifies its tokens must keep its spelling.
  If only an implicit method dereference to `[u8]` is involved, the
  translated receiver still supplies the checked `Deref` and the call can
  stay intact. A second use as an ordinary slice argument still needs
  an edit and the guard rejects that combination.
* The [generic byte input pass](../scripts/rattle/translator/src/borrow_input.rs)
  adapted 13 parameters including methods provided by a sealed trait.
  The shared carrier can supply its bytes with the input lifetime.
  Compiler-selected callers can pass a reborrow or explicitly name the
  new generic argument. The byte operations stay in the original bodies.
  A trait path such as `ByteSlice::is_ascii` can need qualification
  even without a generic input. If rustc infers the bare slice for
  `Self` on a trait from the provider, the caller names that type
  explicitly. An array receiver keeps its original spelling. A
  conflicting import in the other build configuration blocks the edit.
  The [call edits](../scripts/rattle/translator/src/slice_owner/exported/consumer/byte_calls.rs)
  also recognize explicit range indexing on real byte slices and
  arrays and a borrowed `Cow<OsStr>` passed to a byte-slice trait.
  For the OS string the original loan is a match scrutinee. This keeps
  a temporary owner alive until the end of the statement. The new arm
  imports `AsRef` locally so a client extension cannot supply different
  bytes in a module with `no_implicit_prelude`. A competing method
  makes the projected Rust check fail with an ambiguity.
  A separate check for a local generic byte function requires that
  its only observation of the parameter is the standard byte `AsRef`
  conversion. The caller can then instantiate it with a reference.
  Resolving the function by name alone would also change queries of
  the argument's layout or type name. The tests cover both counterexamples.
* The same pass follows the standard `Index<&Q>` implementation across
  forwarding calls. The result borrows the container. A private lookup
  interface can borrow a copy of the key for just one `AsRef` call.
  This accommodates a projected byte-string view as well as `&str`,
  `&[u8]` and ordinary shared references. It also preserves repeated
  observable conversions without caching their result. The pass requires
  an elided shared key lifetime on every member of the connected set.
  A named key lifetime, another observation of `Q`, or a conflicting
  test configuration stops the conversion. Independent input-returning
  operations keep the original longer loan. See the [key tests](../scripts/rattle/translator/src/borrow_input/tests.rs)
  for an alternating conversion, a short-lived key, a missing key and
  rejected declarations.
* The [consumer](../scripts/rattle/translator/src/slice_owner/exported/consumer.rs)
  follows implicit dereferences, borrows, returned ranges, individual
  element references, explicit trait calls, function items, collection lookups
  and `Cow` matches. A local subrange leaves the parent usable.
  A returned subrange can move the exclusive reference or freeze it for
  shared access. A returned byte reference retains the caller's storage.
  The collection rules check the key type, collection and operation,
  including calls using an associated function and the index operator.
  A shared key just needs a new borrow. A query on an owning key can use
  a byte slice if the original hash and equality operations or the two
  steps of the ordered comparison delegate to the same bytes. A boxed
  key also needs the corresponding byte borrow on the unsized view.
  Resolved `AsRef`, `AsMut`, `Borrow` and `BorrowMut` bounds carry over
  to generic parameters, local implementations and associated function
  items. The mutable borrow trait still requires its shared counterpart.
  The generated traits live inside a module so a standard `as_ref()`
  in a comparison macro still has its original candidates. Reference
  forwarding for `AsRef` and `AsMut` calls the referent's implementation.
  The Rust dialect requires separate cases for `str` and `[u8]`. The
  observer records the actual referent, even through a type alias.
  The pointer checks follow the resolved standard function, including
  an imported alias. For two references to this unsized type,
  `ptr::addr_eq` compares the slice data pointers and `ptr::eq` also
  compares the lengths. Measuring the referent uses the byte count
  and byte alignment. Raw pointers do not authorize a dereference.
  A test-only import can resolve the same call to an ordinary function.
  In that case the pass refuses to replace it, even if the rustc argument
  adjustments are identical in both configurations.
  Where the type name has disappeared, import removal requires matching
  rustc evidence before and after projection. Public re-exports survive.
* [Copy-on-write projections](../scripts/rattle/translator/src/slice_owner/exported/companions.rs)
  keep the actual `Cow<[u8]>` storage. A discriminant test borrows that
  storage. A consuming pattern transfers an owned vector to the checked
  constructor. Shared and mutable patterns access the stored vector
  through the original transparent wrapper conversions. A borrowed
  payload is available by value. Taking the address of its slot or
  assigning a different borrow into that slot is outside the rule.
  The formatter calls the active payload's implementation. The default
  uses the original vector owner's initializer. The observer checks the
  optimized Rust MIR for the standard `Cow` implementations. It follows
  both discriminants, the projected field, trait selection, formatter and
  return place. For `default` it checks that the owned type supplies the
  value and that it moves directly into the owned variant. The synthetic owner
  deliberately has a different formatter, a nonempty default and
  reserved capacity so those choices affect the result.
* The [Rust metadata layer](../scripts/rattle/translator/src/slice_owner/exported/overlay.rs)
  follows intervening libraries all the way to the consumer. A test-only
  library can itself use the projected API. It is inspected with original
  imports and rebuilt privately with its projected inputs. For generated
  helpers the [script check](../scripts/rattle/translator/src/test_scope/dev/shared/generated.rs)
  requires matching Cargo selections, cfg, environment and output contents.
  Rust test metadata cannot supply a Rattle library.

The ABI and public signatures of the staged Rust types change. The
experiment needs all participating callers. The layout checks do not
authorize foreign calls, pointer casts to an arbitrary unsized type or a
mixture of original and translated Rust metadata. Matching executions
cover only the tested inputs. The Rust metadata layer checks type and
borrow validity and dispatch conditions. It supplies no proof of
equivalence.

## UTF-8, ownership and proof obligations

The first successful package MIR was still well short of type safety
proofs for the unsafe operations. The [byte machine pass](../scripts/rattle/translator/src/byte_machine.rs)
now takes the following steps.

1. [Resolve calls](../scripts/rattle/translator/compiler/byte_machine.rs)
   to the actual scalar constructor, table lookups, state transition
   and caller. Match the code against its typed inventory, including
   both Rust configurations. A different method under the same name,
   an observable extra side effect or an incompatible test configuration
   can disqualify a match.
2. [Read the tables](../scripts/rattle/translator/src/byte_machine/automaton.rs)
   and classify states and bytes by their effects. The proof relates
   the original transitions to UTF-8 prefixes. It covers the special
   second-byte ranges for E0, ED, F0 and F4. Relabeling states and
   classes is a positive control. Admitting a surrogate or a scalar
   above U+10FFFF, or changing a transition used to construct a
   character, is a negative control.
3. Move the selected bodies into Rust-dialect modules with contracts.
   The [validator](../scripts/rattle/translator/src/byte_machine/validation.rs)
   relates successful returns to the stock `IsUtf8` specification and
   errors to `IsError`, including the valid prefix and optional error
   length. Recovery must refer to the original slice after backing up.
   [Prefix dispatch](../scripts/rattle/translator/src/byte_machine/validation/dispatch.rs)
   gives the selected ASCII scan an obligation to return the exact
   number of initial ASCII bytes. This includes the upper bound and a
   non-ASCII byte immediately after the prefix when one exists. The
   selected backend and its calls stay intact. The fast loop can
   advance across such a run from an accepting state.
4. [Follow the byte borrow](../scripts/rattle/translator/src/byte_machine/valid_text.rs)
   through the selected sealed projections. An unchecked cast requires
   valid UTF-8 for the exact input. Checking an empty subslice cannot
   justify casting the whole input. The success arm of a checked
   transfer returns the original bytes. The failure arm retains both
   the vector and the error information. Getter proofs check the
   returned fields. Mutable projections describe the old and final
   bytes of the loan. Single-byte edits require the actual inherent
   vector operation on the entire projection. The [query proofs](../scripts/rattle/translator/src/byte_machine/valid_text/Queries.antt)
   connect ASCII, first non-ASCII and UTF-8 answers to the scan and
   validation results.
5. The [borrowed receiver rule](../scripts/rattle/translator/src/byte_machine/valid_text/borrowed.rs)
   handles a stock limitation in
   `compiler/traits/src/check/unsized_impls.rt`. A trait with an
   unsized impl cannot carry this default method's contract. Its
   actual receivers are sized shared references. The rule requires
   a private seal, the explicit slice method, a const-generic array
   impl using the default, identity byte projections and the standard
   unchecked cast. Both compiler configurations have to agree. It
   moves the operation to a hidden sealed trait of those shared
   references, with a view of their exact bytes as the ghost model.
   The two unsafe bodies and both identity projections come from the
   selected source. Six claims address the two call preconditions,
   the two returned strings and the two byte views. The
   [client rule](../scripts/rattle/translator/src/slice_owner/exported/consumer/text.rs)
   requires the specific method's rustc definition and matching
   adjusted receiver. It retains the original argument once. This
   changes the generated trait API. A new client using a trait object,
   a method item or indirect dispatch needs a separate check.

The generated contracts are obligations. A checked use of a contract
is conditional on its implementation satisfying that contract. For
example, the query proof cannot supply the scanner proof. An
unanswered goal in that chain prevents a strict executable verdict.
These content models do not state pointer identity or capacity. The
drivers check those properties separately. The
[allocation counter](../scripts/rattle/translator/src/slice_owner/exported/tests/differential/allocations.rs)
also matched 114 cases in original and projected Rust.

### Immutable byte cursors

The [word cursor analysis](../scripts/rattle/translator/compiler/word_cursor.rs)
recognizes a group with private byte pointer parameters and immutable
slice entry points. Each invocation tree has a single slice origin.
The observer follows local bindings, calls, steps, comparisons,
address conversions and reads in both compiler configurations. All
uses of every private helper must be direct calls inside the group.
Passing a helper as a value, taking a reference to the word, exposing
a pointer through a capture, or using two origins prevents the rule.

The [emitter](../scripts/rattle/translator/src/word_cursor.rs) keeps the
actual slice and represents each position with a `usize`. Order of
positions agrees with order of pointers in a single allocation.
A defined step, including a step to the end position, cannot wrap.
Address calculations use the original slice base and the current
position. The native word operation reads exactly the eight-byte
window at that position. The cast from bytes to a native word is
valid for every bit pattern on this target. The original length tests,
alignment masks, pair loops and tail predicates stay in the source.
There is no substitute search algorithm.

On the selected dependency this accounts for four entry points,
four private helpers, one unaligned and four aligned word read sites
and two single-byte reads. The production theorem action dropped
from 17 diagnostics to six. The isolated test includes the complete
scalar module and its own alignment test, as well as the two inverse
entry points and the table builder from its parent. The driver's
2,048 rows represent 2,095,104 pairs of searches over 256 byte values
and eight starting alignments. Each direction is checked against a
simple iterator in the driver. The 54,416-byte output has SHA-256
`e93ad4fee664da4486021947d503dd67fb3b7820ff6a90c21a38a50ec08aa71f`.
In the optimized verdict, both directions retain adjacent 64-bit
loads, the mask and byte tails. The reverse code still has paths to
bounds failure handlers. No throughput claim follows from these checks.

The [load proof](../scripts/rattle/translator/src/word_cursor/proof.rs)
requires the offset plus eight to fit in the original slice. The
result is the little-endian value of that window modulo the word
size. The [loop analysis](../scripts/rattle/translator/src/word_cursor/windows.rs)
shares the same inline operation between the two first words and
the four aligned reads. The compiler resolves the two minima to the
standard function on native unsigned integers. Spelling these as
primitive calls gives Rattle its existing bound for the minimum.
The scalar load has a separate strict bound and returns the byte at
exactly that index. Ten explicit goals cover the two results and all
eight calls.

Each of the four loops has a cursor invariant. The byte tails must
start with the original slice boundaries and an in-range cursor.
Every successful entry or tail result lies within the slice. The
private difference of two addresses uses the corresponding offsets
in the same allocation and requires the subtrahend to be no larger
than the minuend. Rattle checks the invariants and the result bounds
using tactics scoped to those functions. The translator verifies
the Rust input digest again before publishing the proof. The search
driver digest is
`532807af0225d455bf93755558d493b667bf75357417e01b5c91e37ecd133dde`.
These checks cover load safety and returned indices. Correctness
of the match predicate still depends on the differential test.

The negative controls change the byte order, reduce the minimum
available length to seven, offset a word read, place a cursor just
past the end or return the wrong byte. Check for the intended proof
diagnostic in each case. A failed build for an unrelated reason is
insufficient.

### Shared ASCII suffix

The final scalar search used by the ASCII scanner is a separate
experiment. The [suffix rule](../scripts/rattle/translator/src/word_cursor/tail.rs)
requires a private, closed set of calls with the base, end and cursor
from one slice. The analysis resolves the pointer origins, updates,
debug checks, difference operation and all uses of both helpers. The
two Rust configurations must agree on the selected functions. The
vector loops keep their original instructions and call the translated
suffix at the same position. A changed threshold, return or stride
invalidates the corresponding result or invariant.

Stock Rattle proved the suffix result is bounded by the input length,
all bytes visited from the starting offset have their high bit clear
and a byte at the result has its high bit set. The reference harness
uses the selected source directly. Two strict runs matched on 66,033
rows and 935,427 bytes including all one- and two-byte inputs and every
starting position in longer alignment cases. SHA-256 was
`bc03aecc3439892bfec2eb6714b5ec831389152446eaa4ca6b33a07cf77ed300`.
The isolated library and driver labels ended in
`ffb5984b87a4ba02e979f873b606ce092527a3be2b9debcaa84b65c4c2dfd19b`
and `25aca2aa7ac111e6fb340d59c5792f4a555c285a04702af4d220f7af9011e0cc`
respectively, before the crate names. The vector caller and the
top-level dispatch still have their own proof obligations.

### Inserting borrowed bytes

The release method calls `AsRef` once, reads the old length, asserts
the index and reserves space. A memmove shifts the suffix, a
non-overlapping copy fills the gap and `set_len` exposes the result.
The stock public `Vec::set_len` contract permits shrinking only.
The [translation](../scripts/rattle/translator/src/byte_machine/valid_text/calls/gap.rs)
retains the original code through the reserve. It requires the same
sealed identity projections as the other owned transfers. Rustc
resolves the assertion, conversion, standard pointer operations,
vector methods and byte element type. A separate syntax check matches
the arithmetic and argument order in both configurations. The input
and the selected projection must both satisfy the check.

The generated caller takes the reserved vector, transfers its allocation
to the two copies, then reconstructs the vector with the original
pointer and capacity and the new initialized length. Offsets use the
address and provenance of the same allocation. The first copy retains
the original suffix count and overlap semantics. The second uses
stock `copy_to_raw`, which calls `copy_nonoverlapping` for the full
source slice and carries the shared read permission. Rattle aliases
`core` to `std` under a Rust source root. The generated
`rt_byte_operations` crate re-exports the four stock operations
needed by the proof. It defines no functions or foreign bindings.

The [allocation proof](../scripts/rattle/translator/src/byte_machine/valid_text/calls/gap/ByteGap.antt)
uses the original allocation token throughout. It splits the initialized
prefix and the spare capacity, moves the suffix within one run, copies
the borrowed slice and rejoins all the permissions. Its postcondition
is the original prefix followed by the exact borrowed bytes and the
original suffix. The trait method states that the prefix and suffix
are preserved around an inserted list. Stock Rattle rejected a clause
referencing the method's own generic `AsRef` bound. The proof is partial.
The abstract `reserve` contract hides capacity, so the generated
transfer checks for sufficient space and aborts on allocation failure.
That guard is unreachable after successful Rust reserve. A normal return
cannot use an insufficient buffer.

The optimized [insertion driver](../scripts/rattle/translator/fixtures/byte_insertions.rs)
checks 8,312 cases with spare capacity and with possible growth. It
checks address and capacity retention when no growth is needed, exact
contents, one conversion and one destructor. Its four errors cover an
empty vector, an index just beyond the end, the maximum index and a
conversion that panics before an invalid index is checked. Original
and projected Rust agree including panic payloads. The stdout SHA-256 is
`97171f78461f12b22655b983b918766634811043e96e54d3606610ead455483d`.

The [isolated check](../scripts/rattle/translator/src/byte_machine/valid_text/tests/transfer/insertion.rs)
verified the selected method and helper. Its strict executable matched
the 8,312 rows twice and aborted with the four expected messages.
The library digest was
`6044aee5fe609a5aa337b95cd5d29afc2e7d0da3f52b7065172dd24677251528`
and the driver digest was
`5bba4113fa41b3a64502be18281adcd9a28cd79d4d588a1b0a2abfafb5c0a771`.
Changing the starting offset to zero, the suffix count to zero or the
new length to the old length each caused a proof error in `ByteGap.antt`.

### PE name records

Rust packs two size-checked records into 64 bytes each. In a control
with the actual imported field types Rattle gave one 72 bytes, even
after the declaration was sorted by Rust offset. The
[layout rule](../scripts/rattle/translator/src/slice_owner/exported/consumer/layout.rs)
requires a direct transparent byte owner, a monomorphic named struct,
a dense rustc layout, agreement under both configurations and an active
size assertion that resolves to the standard function on this very
record. It excludes existing representations, destructors and any
change of order among fields needing drop. It fixes the declaration
order with `repr(C)` in generated code, retains the size assertion and
adds checks for size, alignment and every offset. This supplies no
foreign ABI evidence.

The original derives can observe field order. Hash, comparison and
Debug use a borrowed view with the same field names, name of the
structure and declaration order. Clone copies owners in source order.
An independent 40-byte case checks all 256 byte values, hashes recorded
as input bytes and deep clones. A shadowing size function, a disabled
guard and a changed drop order do not activate the rule.

The [PE driver tests](../scripts/rattle/translator/src/slice_owner/exported/tests/storage/clients.rs)
include all of `bald-pe-definition-types` and selected declarations
and operations from the request, write-type and quoted-word modules.
They compare the strict executables twice with the corresponding
complete Cargo libraries. The name assignment case checks GNU and
LLVM policy and ownership on 2,112 rows, 983,208 bytes, SHA-256
`02899322888bd3583e47a8552e3dc4ddaea97f29597e27ad684a600718173a30`.
The record case checks 1,024 rows, 375,749 bytes, SHA-256
`8e3b4446acafba46d118b04c8fa28c742df6bf1bf64e10ce486579ed420ba833`.

### Outstanding full-graph proofs

The final release probe passed MIR for both libraries. Request the
strict actions for the same generated sources with the following commands
after the standalone probe in the next section. The build exits nonzero.

```sh
label=$(python3 -c 'import json; print(json.load(open("target/selection/plan.json"))["packages"]["bstr"]["label"])')
(cd target/isolated/rattle && bazel build --jobs=1 --keep_going "$label")
```

* The production theorem for `bstr` reported two diagnostics.
  `ascii-first_non_ascii_byte_sse2` has unanswered load and loop goals.
  `ascii-rattle_byte_scan-first_non_ascii_byte` needs the exact
  `AsciiRun` fact from the scanner. This is the next point of contact
  with the SIMD work. The scalar suffix proof leaves the vector loop
  and its optimized loads intact.
* The former diagnostics for the borrowed unchecked UTF-8 conversion,
  the scalar suffix and `ByteVec::insert_str` no longer appear.
  The strict checks on isolated items below establish their own
  verdicts. The full library still has none.
* The separate test action reported two missing `quickcheck!` macro
  expansions with the production inputs. The optimized Rust tests
  below include the crate's own locked test dependencies.
* The same request reported 68 production diagnostics and 13 test
  diagnostics for `memchr`, plus three foreign functions in `rt_cpu`.
  Counts refer to diagnostics and can share a root cause. This branch
  supplies no foreign axioms.

## Compiler checkpoints

The first reach attempt stopped on the public unsized slice. The
first interface attempt on a complete generated dependency later
reported 13 unsupported mutable string references. After the interface
passed, the first MIR attempt reported 360 errors. Borrowing the slice
references reduced this to two lifetime errors for `Cow<str>`.
These numbers are diagnostics from the stage-one bootstrap executable
of the pinned Rattle checkout. The final two errors disappeared once
the named borrow lived through the call.

The complete generated provider with label digest
`1070e77ceb9f91e4d93318e0e48da28b5be41fc30bca5e8f85e8ee3f1a744603`
passed both `interface` and `mir` with this bootstrap executable, as
did the original selected `memchr` translation and the two support
crates. This checked the sources on disk without any intervening edits.
It used the stage-two library interfaces. The same diagnostic accepted
all 19 directly projected drivers, including explicit indexing and
the owned OS string temporary. A separate `--tests` pilot
on the normal release inputs stopped at two missing
`quickcheck::quickcheck!` calls. Test-only crates are outside those
inputs. None of these diagnostics supplies a theorem or a verdict.

An early diagnostic of the version-script graph reached `fastrand`
via `bald-execution` and `tempfile`. Stage one trapped while building
the interface. The stage-two self-hosted compiler accepted the exact
same source and features through MIR. No changes to `fastrand` were
necessary. Stage two also interpreted the independent copy-on-write
control. It returned 0 and printed `packet bytes` and `owner/77 vector`.
That check used the MIR from the bootstrap compiler. It was unproved.

## Reproduce the release selection

```sh
./run reach bald bald-symbol-pattern --release
pattern_run=$(readlink -f target/reach/bald)
./run probe bstr@1.13.1 --release
bstr_run=$(readlink -f target/selection)
python3 -B audit/byte_family.py "$pattern_run"
./run reach bald bald-symbol-pattern bald-version-script-lex \
    bald-version-script-quoted bald-version-script-parse bald-version-script \
    bald-coff-tail-merge bald-pe-export bald-pe-import --release
core_run=$(readlink -f target/reach/bald)
python3 -B audit/byte_family.py "$core_run"
roots=$(python3 -B audit/byte_family.py "$pattern_run" --roots)
./run reach bald $roots --release
family_run=$(readlink -f target/reach/bald)
python3 -B audit/byte_family.py "$family_run"
combined=$(python3 -B audit/byte_family.py "$pattern_run" --combined-roots)
./run reach bald $combined --release
combined_run=$(readlink -f target/reach/bald)
python3 -B audit/byte_family.py "$combined_run"
```

The [cohort audit](../scripts/rattle/translator/audit/byte_family.py)
reconstructs the closure from the captured application units. It counts
1,031 affected packages including the binary. In the historical release
survey, 52 had only the known byte-string blocker. Taking the 22 maximal
members of that set requests the whole cohort and its dependencies. The
audit separates packages outside a run, generation failures, generated
trees without probe results and actual compiler stages. It checks the
invocation, package digests and Cargo identities. The exclusion of paths
through SIMD, parallel writes and compression is accounting for overlap.
It does not alter the selected units.

The `direct` report also covers all 47 direct imports of `bstr`, including
ones with competing blockers. Nine are also members of the historical
cohort. The combined request uses 15 maximal roots to cover their union
of 90 packages, with 594 packages including dependencies. A dependent counts
as passing MIR only when its own probe passed and every prerequisite has
MIR. A foreign declaration or partial binding is distinguished from a
translated library. The `blockers` field traces failed dependencies in
the current run, independently of the historical grouping.

The last completed combined run passed 287 of 594 through MIR
(251 workspace and 36 external). There were 11 direct failures,
295 blocked packages and one partial binding. Nine direct importers
passed MIR, with 38 blocked. This predates the borrowed index change.
That run hit `&Q: Bytes` in `bald-input-cache-index` on paths to 24
direct importers. The focused run after the fix was

```sh
./run reach bald bald-input-cache-index --release
```

It passed the index and 23 more packages through MIR, with one partial
binding. The [key fixture](../scripts/rattle/translator/fixtures/cache_keys.rs)
added 512 matching Rust rows and five index unit tests. Other paths to
those importers still encounter SIMD, parallel-write or compression
blockers. A second combined run was stopped during generation at wrap-up.
Rerun the combined command to measure the net change. The focused
result alone cannot establish an increase in the combined total.

Adding `bald-coff-archive`, `bald-pe-definition`, `bald-pe-implib`,
`bald-pe-export-request` and `bald-pe-dll-import` to the focused
request selected 96 packages in the initial generation check. It
produced 80 trees. Nine of the 17 direct byte clients in scope generated.
The other eight ran into `fearless_simd` or `crc32fast` on other paths.
This run stopped before stock compiler probes. For example, a successful
PE archive comparison with Rust gives no MIR result for that package.

## Rust controls

```sh
cargo test --locked slice_owner::exported -- --test-threads=1
cargo test --locked slice_owner::exported::tests::locked_exported_views -- --ignored --exact
cargo test --locked slice_owner::exported::tests::differential::selected_byte_drivers -- --ignored --exact --nocapture
cargo test --locked slice_owner::exported::tests::differential -- --ignored --test-threads=1 --nocapture
python3 -B -m unittest discover -s audit
```

The upstream control compares five optimized Rust configurations.
They use the unmodified dependency, its byte projection, that
projection with the 59 selected slice defaults expanded, then the
word cursor projection and finally the UTF-8 validator. Each passed
40 unit tests and 158 doctests. Six examples are ignored upstream.
The normal edge to `memchr 2.8.3` has `alloc`, `default` and `std` from the selected
release graph. The dependency's own lock supplies three test imports.
The [downstream control](../scripts/rattle/translator/src/slice_owner/exported/tests/differential/downstream.rs)
waits for both Rust graphs so a crate's test can import a sibling which
is built later in normal dependency order. It compares the exact names
of successful tests. The 25 unit suites passed 101 tests in each build.
The number of active tests is target-specific.
For example, the Windows path test in `bald-reproduce` is inactive here.

The separate `release_client_inputs` check prepared all 52 members of
the historical cohort from the 162-library graph. Rust accepted the
staged inputs in library and test configurations. Seven libraries
needed additional test dependencies. Two clients depend on a test
helper that uses a build script, and `bald-reproduce` reads a sibling
option schema only in tests. The check requires evidence for all three
and stops before applying the translation rules.

The [integration check](../scripts/rattle/translator/src/slice_owner/exported/tests/differential/suites.rs)
used 194 release libraries and three test helpers. It compared 189
libraries against Cargo's integration test graph, down to each direct
import. The other eight are release leaves outside the test selection.
The check compiles each target separately, including the standalone
allocation test. It matched 630 tests in 186 targets from 35 packages.
The results include 31 symbol-pattern tests, six lexer tests and 85
version-script tests. Six Kani-only targets were inactive. The current
selection includes the cache index as a 195th release library. The
630-test measurement predates that addition.

The [differential tests](../scripts/rattle/translator/src/slice_owner/exported/tests/differential.rs)
select target units after Cargo feature unification for the release
application. They compile both the original and byte-projected graphs
with rustc. This isolates the byte changes from later Rattle-only edits.
The last downstream driver comparison used 187 libraries. The two
providers and 60 clients were rebuilt in the second graph. The consumer
pass edited 13 clients. The library and test configurations can use
different portions of a source file, so this count includes edits in tests.
I compared package IDs, features and original source hashes for all
187 against the captured application.

For an iteration on the complete provider alone, `selected_byte_drivers`
loads only the selected `bstr` and `memchr` units and runs all 25
direct cases. Setting `BALD_BYTE_DIRECT` to a new directory exports the
paired Rust references and checked clients for this scope.
`byte_overlay_vs_original_rust` always requires the downstream graph
and uses `BALD_BYTE_DRIVERS` for its own export.

Each original and projected driver runs twice. The 54-driver run
matched stdout, stderr and exit status. Its 24 direct drivers produced
88,128 output lines. The 30 downstream drivers produced 26,245 output
lines and 300 warning lines, all from the version-word corpus. The
direct rerun with insertion passed all 25 drivers with 96,440 lines.
Taking these two measurements together gives 55 distinct cases and
122,685 output lines per side, excluding repetitions.
Separate processes check ten bounds failures, eight assertion failures
and four insertion failures for matching panic messages and exit code
101. The test also runs the assertion driver with debug assertions
enabled. Three more failures have to appear then. The same cases must
exit successfully in release mode. The panic comparison omits the
header with the source location and thread ID.

The Rattle runtime aborts on panic. The
[executable audit](../scripts/rattle/translator/audit/byte_strings.py)
requires a repeatable signal and message with no stdout or generated
files. It compares all eight assertion and four insertion payloads exactly. For the ten
indexing cases the runtime gives a bounds category without Rust's
numeric indices. The check requires the expected category in each
case. This leaves both unwinding and the detailed bounds messages
different from Rust.

The [application metadata check](../scripts/rattle/translator/src/slice_owner/exported/tests/differential.rs)
rechecks all 1,030 affected libraries, 47 of which directly import
`bstr`. The provider and 18 clients needed source edits. The latter are
`bald-symbol-pattern`, `bald-version-script`, `bald-layout-version-checks`,
`bald-resolve-symver`, `bald-layout-dyn-scan`, `bald-layout-dyn-strings`,
`bald-coff-archive` and eleven PE libraries. This particular check runs
the library configuration only. The generation pipeline also checks Rust
test configurations, including private test libraries.

The `all_direct_clients` test checked the library and test configurations
of all 47 direct importers. Their closure contains 585 libraries, 276 of
which depend on or provide the byte API. Fifteen clients needed edits and
seven needed additional test imports. An earlier attempt to check tests
for every intermediate library stopped at `bald-input-copy-hash`. Its
guard-page tests select an additional `nix` feature. The direct-import
check keeps intermediate libraries in their release configuration and
uses the existing resolver to replay the direct importers' locked test
inputs against the projected release metadata.

The [symbol-pattern fixture](../scripts/rattle/translator/fixtures/symbol_patterns.rs)
exercises GNU and LLVM symbol and section matching, invalid UTF-8,
character classes, escape direction, reversed ranges, malformed patterns,
exact names and packed sets. Its 590 pattern inputs include 178 with
invalid UTF-8. Each successful parse supplies a bitmap for 401 names.
The original Rust and projected Rust produced the following results.

| Grammar | Successful parses | Errors | Matches |
| --- | ---: | ---: | ---: |
| GNU symbol | 590 | 0 | 8,304 |
| GNU section | 590 | 0 | 8,145 |
| LLVM symbol | 410 | 180 | 5,557 |
| LLVM section | 388 | 202 | 5,563 |

The fixture also checks individual answers. GNU accepts `[a-` but it
matches none of these names. LLVM rejects it. For single-byte names GNU
matches ten digits for `[[:digit:]]` and no bytes for `[!]`. LLVM matches
no single byte for the first and all 256 for the second. For `fo\o`, GNU
symbols and LLVM sections match `foo`. GNU sections and LLVM symbols
match the spelling with the backslash. A literal byte `ff` does not
match the UTF-8 encoding of the replacement character in either mode.

The version-script drivers exercise token
spans, quoted bytes, warnings, malformed input, parsing, wildcard
selection, collating and names retained after the input mapping is
dropped. The COFF drivers compare the output table and every returned
offset. In the malformed input `size\0x\0`, the original reader filters
out the empty entry without advancing the source offset. The fixture
records the resulting six zero bytes and offset 4.

Further controls exercise these distinctions.

* [Byte conversions](../scripts/rattle/translator/fixtures/byte_roundtrips.rs)
  preserve spare capacity and the pointer when recovering the vector
  after invalid UTF-8. They check `valid_up_to` and `error_len`, borrowed
  Unix paths, raw OS strings and collecting a stream of borrowed values.
  [Identity tests](../scripts/rattle/translator/fixtures/byte_identity.rs)
  use two lengths at the same address, mutable and empty views, and
  independently allocated temporaries with observable destructors.
  [Copy-on-write tests](../scripts/rattle/translator/fixtures/byte_cow.rs)
  check all four combinations of source and destination ownership for
  `clone_from`, including the original replacement of a reserved vector.
  They also use named function pointers for borrowed, owned, converting
  and default constructors. The check includes a renamed variant, an
  explicit result lifetime and unrelated `Cow<str>` constructors.
  [Formatting tests](../scripts/rattle/translator/fixtures/byte_formatting.rs)
  cover 268 byte sequences in five modes. A writer fails after each
  possible output prefix, including positions inside multibyte
  characters and escapes. The checks compare all prefixes and error
  returns across shared, mutable, boxed, vector and both `Cow` values.
  [Explicit copies](../scripts/rattle/translator/fixtures/byte_copies.rs)
  check 260 cases including the difference between `boxed.to_owned()`
  and `(*boxed).to_owned()`. The former returns another box. The latter
  calls the original byte-string copy and returns a `BString`. The
  checks also cover `clone_into` with spare capacity and the address
  of a borrowed range within either kind of `Cow`.
  [Borrowed queries](../scripts/rattle/translator/fixtures/byte_queries.rs)
  compare lookups, mutations, splitting and removal for shared keys,
  vector owners and boxed strings. The test checks evaluation counts and
  the address of a vector recovered from the split tree.
* The [allocation check](../scripts/rattle/translator/fixtures/byte_allocations.rs)
  uses the workspace's allocation counter in 114 cases, including empty
  values and sizes up to 65,537. It checks allocation requests, frees
  and bytes for transfers, copies and failed UTF-8 conversions.
  [Generic clients](../scripts/rattle/translator/fixtures/byte_traits.rs)
  test a separate implementation with a mutable invocation count.
  They check both explicit calls and method items passed to iterators.
  The [forwarding cases](../scripts/rattle/translator/fixtures/byte_forwarding.rs)
  check nested references and a conversion that returns only the three
  inner bytes of a five-byte array. Calling the conversion twice must
  leave the two outside bytes intact and increment the counter twice.
* The [PE request driver](../scripts/rattle/translator/fixtures/pe_export_requests.rs)
  follows all byte values through the command-line export grammar.
  Of 792 inputs Rust accepted 531 and rejected 261. Assignment and
  conversion into a writer symbol keep the public name, table name and
  target at their original addresses. Collecting a second request from
  the first allocates a separate copy.
  The [PE rename driver](../scripts/rattle/translator/fixtures/pe_import_renames.rs)
  exercises import aliases, data imports, ordinary names, private
  symbols, export aliases and ordinal imports. It compares 140 cases
  across i386, AMD64, ARM64 and ARM64EC. The original Rust returned 54
  archives and 86 errors. The diagnostics include a raw invalid byte
  followed by NUL in the exported or imported name.
* [Symbol lists](../scripts/rattle/translator/fixtures/symbol_lists.rs)
  cover all 65,536 pairs of byte endpoints, escapes and the transition
  from linear to hashed lookup at nine entries.
  [Mach-O lists](../scripts/rattle/translator/fixtures/macho_patterns.rs)
  check seven architecture variants, object prefixes and colons inside a
  symbol. [POSIX filenames](../scripts/rattle/translator/fixtures/filename_bytes.rs)
  use the existing native C-locale matcher for escapes and brackets.
* [Implicit scripts](../scripts/rattle/translator/fixtures/implicit_scripts.rs)
  compare a pretokenized GNU VERSION clause with a fresh parse after
  dropping the input. They include a pre-existing LLVM script and
  compare the remaining index even on a validation error. [Multiple
  files](../scripts/rattle/translator/fixtures/version_files.rs) exercise
  a cached parse from each grammar, validation of parents across file
  boundaries and anonymous nodes. Among 383 combinations per mode, 318
  GNU and 250 LLVM cases returned errors. [Section selectors](../scripts/rattle/translator/fixtures/script_selectors.rs)
  check indexed claims, file exclusions and short-prefix matching.
* [Quoted version words](../scripts/rattle/translator/fixtures/version_quoted.rs)
  run independently of tokenization. For each possible byte after
  `_Z3foov@`, GNU returns the demangled spelling with the suffix
  converted to UTF-8. An invalid byte becomes the replacement character.
  LLVM rejects this spelling during demangling and then matches the raw
  input. On successful demangling the matcher must not fall back to a
  matching raw name. The test also checks that the quotes stay in the
  node name after the temporary source has been dropped.
* [Token ownership](../scripts/rattle/translator/fixtures/version_tokens.rs)
  injects every byte value after lexing, including the quote character
  itself. It overwrites the original source, edits the token buffers via
  mutable byte views, parses the first node and checks the next token.
  Overwriting and dropping the tokens must leave the node's name, parent
  and pattern intact. A quoted name or parent outside the braces is a
  word in GNU mode and a literal in LLVM mode. The latter keeps the
  quotes in the parsed name. Both modes produce literals inside the body.
* [Location queries](../scripts/rattle/translator/fixtures/script_locations.rs)
  cover 1,024 name spellings in scripts with assignments, aliases and a
  section. There were 373 parse errors. Both modes accepted 255 quoted
  names, including all 128 invalid single-byte substitutions. A command
  line alias using the replacement character does not resolve to any of
  those names. Without quotes GNU accepted 70 names and LLVM accepted 71.
  An unquoted name containing `+` or `-` can be a single assignment
  target but split at the operator in the following expression. In LLVM
  mode this also occurred for `*`, `/` and `^`.

## Strict checks on isolated items

These tests build independent labels with stock Rattle. The tests that
execute a driver check the verdict digest, the separate library typing
and theorem files, and agreement with Rust. The driver can panic on
failed assertions. A verdict does not establish equivalence to Rust or
prove that the input can never cause a panic. The recorded byte counts
and hashes describe the observed executions.

```sh
cargo test --locked word_cursor:: -- --test-threads=1
cargo test --locked borrow_input::tests:: -- --include-ignored --test-threads=1 --nocapture
cargo test --locked word_cursor::tests::strict_ -- --ignored --test-threads=1 --nocapture
cargo test --locked byte_machine:: -- --ignored --test-threads=1 --nocapture
cargo test --locked slice_owner::exported::tests::storage:: -- --ignored --test-threads=1 --nocapture
cargo test --locked slice_owner::exported::tests::pattern_core:: -- --ignored --test-threads=1 --nocapture
cargo test --locked slice_owner::exported::tests::standalone:: -- --ignored --test-threads=1 --nocapture
```

* The [decoder and validation tests](../scripts/rattle/translator/src/byte_machine/tests.rs)
  instantiate the tables, machine and casts from the locked input and
  include deliberately invalid proof obligations. The scalar recovery
  run had 68,483 rows. It checks the longest valid prefix and exact
  invalid length or truncation. The [transfer tests](../scripts/rattle/translator/src/byte_machine/valid_text/tests/transfer.rs)
  cover 65,793 rows and a composed proof that pushing and popping
  through the unique vector view restores the byte contents. They
  exercise the array and slice receivers separately and together.
  The combined label is
  `c113fd1fd0053e69b1f2fefae995f7b14b2f6ad84085095daf4b2acf1ca3bf02`
  for the library and
  `946ff620a04c815e7ff094f06ff650756004a70d605381e021ee4fda3b5de895`
  for the strict driver. Checking only an empty prefix for either
  receiver and returning the wrong popped byte are rejected.
  The independent [public call driver](../scripts/rattle/translator/fixtures/byte_text_cast.rs)
  covers ten resolved spellings, a shadow method and a receiver expression
  that counts its evaluations. All 65,536 byte pairs and eight other
  inputs first go through the standard validator. Only valid inputs
  reach an unchecked call. The paired Rust result has 65,544 rows,
  1,033,955 bytes and SHA-256
  `5f2a13b4a29425f1ed6fdd0d0db1130dac8301b44ae791b34cd33fc724ed7ae3`.
* The [storage test](../scripts/rattle/translator/src/slice_owner/exported/tests/storage.rs)
  takes both storage modules, 82 explicit trait implementations, five
  comparison macros and all 43 invocations from Cargo's selected source.
  It includes Debug formatting, the two directions of the UTF-8 decoder
  and the original character-index iterator. It excludes Display and
  TryFrom, which depend on the full validator or fast ASCII scanner.
  The positive cases compare each verdict against both the selected
  Rust items and the complete Rust release dependency. Ten drivers
  contributed 5,396 rows, including the inverse searches above.
  The storage library digest is
  `cef4b93f38af26bc2ca25bba7231fdf3a1da689a743ce625a7ee4150460079a1`.
  With arguments that trigger failures, eight
  assertion payloads agreed in full and ten bounds diagnostics agreed
  by category. Rattle aborts and Rust unwinds. Three disabled debug
  assertions had no effects.
* The [matcher test](../scripts/rattle/translator/src/slice_owner/exported/tests/pattern_core.rs)
  selects the unmodified GNU byte matcher, class parser, list padding
  and LLVM wildcard and bracket recognition. On 271,453 patterns and
  17 names, the packed output had 1,319 rows and 1,633,985 bytes.
  SHA-256 was `b10262cc327da1803879652465d613b3317d189ff6ea55d3e76a30bdf5d236b1`.
  The memchr-based LLVM normalizer and the compiled pattern sets run
  in the separate whole-library comparisons.
* The [other isolated drivers](../scripts/rattle/translator/src/slice_owner/exported/tests/standalone.rs)
  use the original implicit version lexer module, selected lexer runs
  and export-list functions, and four COFF suffix ordering and packing
  functions. Visibility changes expose private functions only to the
  test driver. Their outputs had 1,349, 271 and 255 rows respectively.
  The implicit lexer covered 1,118,481 short inputs and every byte in
  ten contexts. The lexer run comparison includes all 65,536 byte pairs.

## Checking executables

The following checks use different compilers and have different scopes.

```sh
python3 -B audit/byte_clients.py
python3 -B audit/byte_program.py
cargo test --locked slice_owner::tests::locked_byte_slice_module -- --ignored --exact --nocapture
cargo test --locked slice_owner::exported::tests::public_driver::public_packet_verdict -- --ignored --exact --nocapture
cargo test --locked slice_owner::exported::tests::public_driver::public_cow_verdict -- --ignored --exact --nocapture
python3 -B audit/byte_strings.py --mir-only --keep-going "$bstr_run"
python3 -B audit/byte_strings.py --mir-only --keep-going "$core_run" symbol_patterns symbol_lists \
    version_quoted version_scripts version_words version_spans version_tokens coff_tail_merge coff_suffixes pe_tables
python3 -B audit/byte_strings.py --keep-going "$bstr_run"
python3 -B audit/byte_strings.py --keep-going "$pattern_run" symbol_patterns symbol_lists
python3 -B audit/byte_strings.py --keep-going "$core_run" version_quoted version_scripts version_words version_spans version_tokens \
    coff_tail_merge coff_suffixes pe_tables
```

[Batch comparisons](../scripts/rattle/translator/audit/byte_batch.py)
request the strict library targets together. This avoids rechecking a
failing dependency for every driver. A single Bazel exit code cannot
be attributed to every target. Use the diagnostics from each action.
The second command explicitly skips the theorem request. Both commands
still check the selected graph and the original Rust reference before
and after executing each hosted client.

```sh
python3 -B audit/byte_batch.py "$bstr_run"
python3 -B audit/byte_batch.py --runtime-only "$family_run" \
    symbol_core raw_symbols symbol_lists symbol_storage symbol_patterns \
    version_quoted version_index version_tokens version_words version_scripts \
    version_spans version_implicit macho_patterns file_patterns \
    script_locations implicit_scripts version_files script_selectors \
    script_phdr pe_tables coff_tail_merge coff_suffixes
```

The [additional Cargo tests](../scripts/rattle/translator/audit/byte_clients.py)
select PE and ELF library and integration targets. Selecting just their
packages would change Cargo features. Extra workspace roots restore the application
selection. A preflight compares library sources, package IDs, feature
lists, profiles and direct dependencies to the release graph. The
export-ordinal benchmark runs separately with its original inputs and
iteration counts. Compare the output fingerprints across runs. Elapsed
time is allowed to vary. Adding `bald-pe-driver-inputs` to these tests
would add `nix/mman` through `bald-test-support-base`. Its integration
tests are excluded from this comparison. The executable check below
exercises optional import roots with the application's actual features.

The completed hosted batches compared 24 direct cases before the
insertion change and 22 downstream cases on their respective accepted
graphs. These 46 executables were unproved and linked the native Rust
CPU detector. The commands above are reproduction recipes
for the current selection, which has gained an insertion driver.
Its measured execution used the isolated strict driver described above.

The [whole-program control](../scripts/rattle/translator/audit/byte_program.py)
uses two fresh Cargo target directories and the application metadata
check. The second build routes only the 19 rechecked libraries through
their private source snapshots. In both builds Cargo chooses the release
units. Each host tool and each build script still receives its original
input. The [link checks](../scripts/rattle/translator/audit/byte_links.py)
compare statuses, both output streams and all output files, including
error cases. Each linker runs twice in a fresh directory at the same
path. The checks use LLVM's assembler and object readers. They also
check exported names, ordinals, version requirements and archive
members against expectations. For example, a single question mark in
a COFF root glob pulls the members ending in byte ff or fe. Three
question marks pick up the UTF-8 replacement character. With
`/opt:ref` the tests check which entries survive in the import table
for both a DLL with no entry point and a console executable. They
include data, ordinal-only imports, local definitions and conflicts
between an object and a short import. A PE section
header can point five bytes into a longer symbol. A Mach-O order file
can select the two raw byte names separately by architecture.
This measures the byte projection within a Rust executable.

The three `cargo test` commands request strict verdicts on isolated
controls. The first checks a private slice module. The second uses an
independent public packet library, a comparison macro and a client
without the native CPU detector. The third exercises both variants of
a public `Cow`, a callback that produces the owner's default and
formatters that distinguish the variants. These controls are separate
from the results for the release dependency.

The [driver MIR audit](../scripts/rattle/translator/audit/byte_mir.py)
uses the stock Bazel rule for the same driver library. A small
[Starlark rule](../scripts/rattle/translator/audit/byte_mir.bzl)
requests just its two interface outputs and the transitive MIR files
from `CrateInfo`. The audit checks their paths against the package
labels in the probe and the selected helper and standard libraries.
It records the compiler and output hashes. The `--mir-only` command
still runs the paired Rust controls. It never proves or executes
the Rattle client.

The [release runtime audit](../scripts/rattle/translator/audit/byte_strings.py)
requires an accepted MIR closure for the requested drivers. For
application selections it checks reductions against the captured source.
For the full dependency it requires the standalone release probe. It
checks the actual provider, each requested byte consumer and then the
driver as separate strict library targets. Check the theorem action
label when a build fails. An error from a dependency can prevent a proof
of the requested target from even starting. With `--keep-going` a failed
comparison does not prevent checking independent cases. The command
still reports all failed comparisons and exits nonzero. A known theorem
diagnostic is recorded separately from execution and does not count as
a comparison failure. The release graph uses the existing native Rust CPU
detector. The hosted run requires a separate unproved executable and
checks its marker. No executable verdict follows from that run.

## Handoff order

1. Keep the selected scanner and its `AsciiRun` contract together when
   coordinating the two outstanding ASCII proofs. The raw load proofs
   and the CPU detector are shared concerns with the SIMD work.
2. Check the `FNM_PERIOD` qualification at the Linux binding boundary.
   Rerun the 22 roots before changing the historical 51-of-52 result.
3. Repeat the combined reach, then run the client audit on each newly
   available graph. Use the focused cache-index run to separate key
   conversion errors from the other dependencies. The whole-program
   control and 223 linker cases predate the final cursor, insertion and
   key changes. The application control exercises the nominal provider
   and its clients. The independent key provider has its own
   Rust comparison and reach check.
4. Keep the three result types separate when reporting new coverage.
   A successful probe records MIR. A strict executable needs a verdict
   for the exact artifact. The hosted comparisons have a native Rust
   component and require an explicit unproved marker.

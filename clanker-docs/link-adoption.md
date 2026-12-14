# Which movement retries can succeed

When a data address moves, a replacement patch needs to revisit unchanged
objects that read that address. Placing the additional objects may move
more addresses. [Closure::include](../crates/bald-elf-replace-moves/src/lib.rs)
extends the set of names, requests users of **all** accumulated names and
adopts each such object. It stops before a fourth movement inclusion.
Other retries, such as a fresh liveness calculation, use separate paths.

## Decision and repair theorems

[LinkAdoption](../verification/LinkAdoption.lean) models a sequence of
movement requests for direct ET_REL objects with stable, distinct keys.

* `request_exact` checks the round counter and vetoes names required by
  the link. A promotion also needs an ordinary static x86-64 link, complete
  direct inputs and a name that has not already been promoted.
* `succeeds` characterizes success without running the adoption loop.
  The user lookup must succeed. Charge every changed object plus just
  the users outside that vector. Both budgets allow equality. An already
  whole object needs no further work. A partial one needs recovery of
  its whole placement. A new object needs parsing and recovery. After
  the object budget passes, the check after each push cannot reject.
* `reached`, `no_alias` and `all_rounds` give the exact vector extension,
  preservation of key uniqueness and the count and byte bounds at every
  successful movement step. `length_bound` tracks accumulated names by
  membership. `decline` rules out successful sequences longer than
  three requests from the initial state, even if no new object is added.
* `owners` and `repair` connect to the [movement index and physical
  repair proof](link-closure-mir.md). For a nonempty successful sequence,
  assume the service includes every indexed user and the accumulated
  requests cover the final movement set. The whole objects then include
  every required reader. Revisit these objects and any new or relocated
  sites. Starting from the old file, the selected writes equal the
  translated repair and give the current bytes at every live field.
  The writer needs no further reverse lookup.

The [production policy](../crates/bald-performance-policy/src/fast_relink.rs)
uses the old image size. Integer division rounds down.

| Driver | Objects, clamped to 64 through 2,048 | Bytes |
| --- | --- | --- |
| Native | Image MiB divided by 12 | Larger of 1 MiB and image bytes divided by 48 |
| Rust | Image MiB divided by 40 | Larger of 5 MiB and image bytes divided by 64 |

## Translation and limits

[The extractor](../verification/link_adoption_mir.py) reads pinned Rust
dev MIR for the movement and policy crates. It follows ordinary switch
arms to the reviewed service calls and returns, stopping at the next
iterator step for the user loop. It extracts scalar comparisons, limits,
increments, divisors and floors. Fingerprints guard the reviewed function
and closure bodies, including cleanup blocks. [The resulting Lean
functions](../verification/LinkAdoptionMir.lean) take service results and
branch inputs. The proof trusts this translation, rustc, the meaning of
the event sites and standard library contracts for iteration, maps,
sets, stable key lookup, checked arithmetic and clamping.

An invocation of the theorem needs an initially unique changed vector,
accurate file lengths and identities, representable sums and distinct
stable user keys in each reply. The initial whole set must describe
the already complete objects. A successful whole-placement service must
really complete the object. The model uses lists for set membership and
does not depend on hash iteration order. It assumes no other path changes
the vector between modeled steps. The caller supplies requests, promotion
eligibility facts, Rust-driver classification and service results. Proving
their provenance or that every actual request sequence covers the final
movement set is separate work. The result excludes shared objects,
interleaved liveness and TLS retries, panic and overflow. Refusal yields
no further movement state. The Rust scratch vector can already have
changed at that point.

## Reproduction

Run `scripts/check-relr-proof.sh`, or with the Lean modules already on
`LEAN_PATH`, run `python3 verification/link_adoption_mir.py --check`.
The checks change and reject 13 MIR projections. A [native
probe](../verification/link_adoption_probe.rs) calls both production
budget functions around every object threshold up to the clamp and
around the byte floors, including zero and the largest 64-bit input.
[Replay](../verification/LinkAdoptionReplay.lean) compares 12,316 policy
pairs, exercises a three-step adoption and checks budget, eligibility
and service refusals. The native comparison covers the budget functions.
The sequence examples run in Lean.

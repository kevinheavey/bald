# ELF patch-window proofs

Run `scripts/verify-window-proofs.sh` from the repository root. Install the
Kani 0.68.0 Cargo plugin with `cargo install --locked kani-verifier --version 0.68.0`
and `cargo kani setup`, and put the Z3 executable on PATH.

* **Regular geometry.** Kani calls the production constructor with symbolic
  native-width arguments. On success it checks the decoded count, width and
  stride constraints, and that the last window ends within the contribution
  using checked arithmetic. For any valid index whose local arithmetic fits,
  it checks the actual accessor against the calculated endpoints.
  `regular-window-bounds.smt2` connects these obligations: for every integer
  index in the accepted count, each intermediate fits, the end is in bounds
  and the next start is at least the current end. Z3 must find the negation
  unsatisfiable. This avoids bit-blasting a comparison of two symbolic
  products in Kani. Keep the premises in sync with the constructor assertions.
* **Serial copying.** Kani calls production `copy_window` with arbitrary
  old and input bytes, lengths 0–12, and up to two sorted, disjoint half-open
  windows. It exercises explicit windows and representable compact windows.
  The oracle uses the original endpoints to select the expected source of
  each byte, including the unused buffer suffix. A proof-only fixture supplies
  the postconditions normally established by the patch-plan validator.
  Plan parsing, Rayon scheduling and the large streaming-copy path are
  outside this harness. The integration tests in
  `crates/bald-output-patch-windows/tests/program.rs` exercise larger images.

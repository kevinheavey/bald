Changes to the Aeneas fork for the archive drain (stream 80), on top of 68fef15d. Not for `main`: they belong
in kevinheavey/aeneas. Apply them there with `git am`.

With them `append_rows` in bald-resolve-extract-symbols translates as it ships. In `examples`, c2, c5, a3, d5, e3,
e4, g3 and g4 translate with the patches. b2, g2 and g8 still fail.

Not done: the fork's own tests, and a comparison of the translations of Bald's catalog crates.

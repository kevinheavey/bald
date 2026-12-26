# Bald's private Rayon dependency

This directory vendors Rayon 1.12.0 from crates.io under its upstream
MIT/Apache-2.0 licenses. `Cargo.toml.orig` records the upstream manifest.

Two things differ. A `Vec` collected from an iterator of unknown length
copies its parts together on every thread once they reach 1 MiB
(`append_all` in `src/iter/extend.rs`). Upstream copies them on the calling
thread, which left every other one idle while it faulted in the new pages.
`copy_parts` does it by bytes, not by element type: generic, its jobs came with
every `collect` and made Bald 5 MB larger.

Of several failures, `collect` into a `Result` and `try_reduce` (so also
`try_for_each`) return the first in the order of the items (`src/iter/first.rs`,
`src/result.rs`, `src/iter/try_reduce.rs`). Upstream returns the one that a
thread stored first, so which error a link reported changed from run to run.

The package description marks this private fork as unsupported for external use.
Manifest lint settings silence unused-import and deprecation warnings from
unchanged upstream code on newer Rust compilers.

The package is named `bald-rayon` and its core dependency points directly to
`../rayon-core` (`bald-rayon-core`). The library names remain `rayon` and
`rayon_core`. This makes Bald's existing scheduling extensions available to
external library consumers without asking them for a Cargo patch. Private
package and `links` identities allow an embedding application's upstream Rayon
to coexist, with its own worker registry and global pool.

The manifest excludes upstream's `Cargo.toml.orig` and `.cargo_vcs_info.json`
from the published package, since Cargo reserves both names for files it writes.

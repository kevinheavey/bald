# Replay a pinned library upgrade

This test-only Rust command checks a sequence of GNU x86-64 incremental
links for one shared library with a SONAME and versioned function exports.
It compares every saved PIE client with every publication. It never runs
the linker or the applications during replay.

Use the [publication test](../bald-validate/tests/hosted_publication.rs)
as a recorder example. During the build, put each
[sealed capture](../bald-validate-capture/README.md) in a separate sibling
directory. Give each event a unique directory name using ASCII letters,
digits, underscores or hyphens. Record its manifest SHA-256 and kind in
build order. Pass these events to `bald_validate_application::seal` and
retain the returned history digest separately. This digest authenticates
the complete sequence, including the order and roles of the client links.
The recorder is trusted to observe and include every event.

| Event kind | Evidence required |
| --- | --- |
| `reset` | Independently verified initial layout. A successful reset replaces all previous placement evidence. |
| `moved` | Changed output with a nonempty code extension checked against accepted predecessors. |
| `unchanged` | Identical library capture pin including inputs and output, checked again from its own directory. |
| `client` | Independently verified PIE link that selected the exact preceding library image. |

The sequence must begin with a reset and include a client. The library
driver, command, working directory, SONAME and input paths stay fixed.
Version script changes require a reset. These checks do not infer the
linker's execution path from the output. The recorder checks the route.

Copy the history file and capture directories together, then run

```sh
cargo run --locked -p bald-validate-application -- /path/to/history.json "$history_pin"
```

Use `seal_builds` to bind the published paths and digests, cached clients and
interrupted attempts for a fixed client set. An interrupted attempt must retain
the previous output and publish a fresh result on retry. Pass `--report` before
the history path for per-build totals alongside the comparisons.

The command exits unsuccessfully without a report if a capture is
missing, malformed, unsupported or inconsistent. After complete success,
stdout is a JSON array with each publication and client name, the number
of required strong versioned function imports for that SONAME and the
number missing from the candidate library. A missing requirement at the
original link is an error. A later upgrade or rollback can legitimately
break that requirement. Results are limited to the
[direct function comparison](../bald-validate-provider/src/upgrade.rs).
They do not predict search paths, interposition or calling conventions.

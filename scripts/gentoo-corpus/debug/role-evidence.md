# Draft debug case roles

Use Python 3.11+ with PyArrow 17+. All inputs are local. Keep the JSON
private, especially paths and excerpts from install rules. From the repo root
with the public files below in an external directory D, run

```sh
p=scripts/gentoo-corpus/debug
python3 "$p/role_evidence.py" --debug "$D/pilot.parquet" \
  --release "$D/release.parquet" \
  --rules app-admin/fetchlog-1.6 "$D/fetchlog.ebuild" \
  --rules app-admin/genromfs-0.5.7 "$D/Makefile" > "$D/hints.json"
ROLE_PUBLIC="$D" python3 "$p/test_role_evidence.py"
```

For new links pass the unedited [ownership draft](review-owners.md) JSON
as --debug. Its candidate keys distinguish repeated captures. The tool
ignores existing decisions and suggestions. It assumes ownership candidates
have already passed the link eligibility checks. Public Parquet inputs
also supply exit and output kind. Repeat --rules for each relevant local
ebuild or Makefile. Omitting it leaves only release and name evidence.

Successful release links must agree on the role at the same exact CPV
and normalized POSIX output path. Check the listed release IDs for
relinks, configuration differences and temporary files. A single release
link can match multiple debug captures. Package names and same-basename
links elsewhere are context only. A matching install source can corroborate
shipment or flag a contradiction. The scanner compares basenames from
single-line dobin, dosbin, doexe, dolib.so, their new variants and simple
install commands with optional octal -m. It does not evaluate variables,
conditionals, patches, targets or actual installation. Missing hints say
nothing about shipment. Verify source identity, paths, effective build rules
and final installed artifacts manually before assigning any role in a
separate review. Every case decision stays null. No approval is generated.

## Reproduce the public tests

Use [the corpus revision](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
and [the sources revision](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
The CLI enforces the root index SHA-256. The public test also checks
the pilot and both rule files. Verify other local rules independently.

| Local name | Public input |
| --- | --- |
| release.parquet | Corpus root invocations.parquet |
| pilot.parquet | gentoo-debug/recovery-20261230/w001/part-01/invocations.parquet |
| fetchlog.ebuild | Sources gentoo/app-admin/fetchlog/fetchlog-1.6.ebuild |
| Makefile | genromfs-0.5.7/Makefile from sources distfiles/d4/genromfs-0.5.7.gh.tar.gz, archive SHA-256 `2d16d217b11a28809454ddab0cd7c1c0865af8ea79ac0e86af03ab82320f02ab` |

Both pilot links match shipped release cases. The brltty regression uses
two public release rows for libbrlttysal.so and a synthetic candidate at
that path. Even with an install hint the conflicting roles remain unresolved.
Without ROLE_PUBLIC the tests exercise the small fixtures only.

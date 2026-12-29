# Desktop source recovery

From the repository root, use Python 3.11+, PyArrow and curl. Choose a trusted
scratch cache and a fresh output directory outside Git.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Desktop
python3 -B "$d/test_desktop.py"
python3 -B "$d/resolve.py" --cache /tmp/desktop-inputs --out /tmp/desktop-stage
```

At kheavey/gentoo-linker-corpus revision
74401795299e7be1654b8dd0f72a8b41ab0f639e, count distinct root invocation
CPVs. Subtract CPVs with any zero exit in the 399 debug invocation tables,
then exact CPVs already in kheavey/gentoo-linker-corpus-sources revision
d816a027f196fc4fa25e17e3fa50815deac0e394.

| Category | Release | Debug | Additional indexed | Gap |
| --- | ---: | ---: | ---: | ---: |
| gui-libs | 34 | 15 | 9 | 10 |
| x11-misc | 212 | 150 | 45 | 17 |
| x11-wm | 39 | 13 | 11 | 15 |

The OCaml helper checks the ordered paths and SHA-256 digests of the shards
and selected Gentoo recipe files. The release indexes fix the USE settings.
The filename rules apply only to these reviewed recipes at Gentoo
57dec8dc002a965c647f8d7acd4ffb459e7a31fc. Strip Gentoo revisions, match
the single versioned tarball including goomwwm's .gh suffix, and account
for the libX11 and wmii+ixp names. wlroots and xdg-desktop-portal-wlr list
unconditional .sig files. Polybar's Manifest also contains an .asc file
that its recipe does not request. Review these choices again if pins change.

The Libraries helper screens restrictions, checks public indexed files and
Gentoo mirrors, and verifies size, BLAKE2B and SHA512 plus indexed SHA256
when available. Access refusals stop fallback for that file. No recipe runs.
Signature files are checked as distfiles. This does not authenticate signing
keys or establish redistribution rights.

Only complete sets enter sources.parquet. Each CPV has the sources.py local
layout with tree/, build/distfiles/, reconstructed recipe.json and the six
source columns from gentoo-debug/recovery-20261230/w001/part-01. Supply
shared eclasses, profiles and capture settings separately. Consult report.json
for restricted, missing or partial results. Any unresolved CPV gives a
nonzero exit. A fatal input or integrity error can leave no report.

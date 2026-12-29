# Recover the five GUI source categories

Run from the repository root with Python 3.11+, PyArrow and curl. Choose a
trusted cache and a fresh output directory outside Git.

```sh
dir=scripts/gentoo-corpus/debug/source_gaps/GuiSources
python3 -B "$dir/resolve.py" --cache /tmp/gdata --out /tmp/guiout
GUI_OUTPUT=/tmp/guiout python3 -B "$dir/test_gui_sources.py"
```

Without GUI_OUTPUT the tests omit the staged output check. The resolver uses
anonymous HTTPS and rechecks cached bytes. Use a fresh cache after corruption.

## Pinned selection

At kheavey/gentoo-linker-corpus revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, take distinct CPVs from root
invocations.parquet. Subtract successful packages across all 399 gentoo-debug
package tables (build_ok, zero bfd_exit, positive cases), then exact CPVs in
kheavey/gentoo-linker-corpus-sources sources.parquet at
`d816a027f196fc4fa25e17e3fa50815deac0e394`.

| Category | Release | Debug | Further indexed | Staged | Unresolved |
| --- | ---: | ---: | ---: | ---: | ---: |
| app-editors | 67 | 31 | 27 | 9 | 0 |
| gui-apps | 31 | 14 | 9 | 8 | 0 |
| x11-apps | 81 | 76 | 0 | 5 | 0 |
| media-fonts | 7 | 0 | 2 | 5 | 0 |
| app-arch | 91 | 81 | 6 | 4 | 0 |

Cross-checking zero-exit debug invocations instead changes only the
classification of app-editors/lpe-1.2.8_p20210401, already indexed.
[archives.txt](archives.txt) lists every recovered CPV and its complete
release distfile selection. The reference run fetched 35 filenames from
distfiles.gentoo.org for 37 CPV/file rows with 33 distinct SHA-256 digests.

The Haskell resolver supplies the unchanged index and Gentoo snapshot hashes
and reads recipe files at `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
The reviewed selection includes X.Org inherited archives, Vim's shared
patches, the kcfonts patch and unconditional signatures for mako, slurp
and swaylock. Release USE disables test and verify-sig, excluding vis tests
and optional Vim Classic signatures. Review the mapping again on pin changes.
The Libraries resolver screens release and literal recipe restrictions,
stops on HTTP 401/403/451 and checks Manifest size, BLAKE2B and SHA512 plus
indexed SHA-256 when applicable. No recipe runs or distfile extraction.

## Evidence

report.json lists staged, missing, partial or restricted outcomes. Only
complete CPVs enter sources.parquet and receive a directory containing
tree/ (exact ebuild, Manifest, metadata and auxiliary files where present),
build/distfiles/, recipe.json and sources.parquet. The six columns and bare
filenames follow gentoo-debug/recovery-20261230/w001/part-01. A nonzero exit
means incomplete coverage or a fatal error. Check for a finished report.

The configurations reconstruct release settings. Shared profiles, eclasses
and campaign overrides remain external. The static screen is specific to
these pins. Recovery establishes neither build success nor redistribution
rights, and signatures are checked as Manifest files only.

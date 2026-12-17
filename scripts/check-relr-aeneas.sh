#!/usr/bin/env bash
# Check the RELR encoder, settlement, writer, decoder and table lookup in both overflow modes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
pin=1e400446207352d4b2797d79e913f8a14d4a132f
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" ||
      $(git -C "$fork/charon" rev-parse HEAD) != "$(tail -1 "$fork/charon-pin")" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi
if [[ ! -x $fork/bin/aeneas || ! -x $fork/charon/bin/charon ]]; then
    echo "Build Charon and Aeneas first. See clanker-docs/relr-rust-encode.md" >&2
    exit 1
fi

# Resolve the fork's Lean environment before leaving the Lake project.
cd "$fork/backends/lean"
unset LEAN_PATH
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
"$lean" --version | grep -F 'version 4.36.0,'
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
# These modules also build with Lean 4.12, which uses the older if_pos names.
for mod in RelrCodec RelrHistory RelrScan RelrDecodeBounds RelrMapping RelrReaderSpec; do
    cp "$root/verification/$mod.lean" .
    if [[ $mod == RelrMapping ]]; then
        # Lean 4.36 renamed this lemma. Only its two proof references change.
        sed -i 's/List.find?_eq_some\./List.find?_eq_some_iff_append./g' RelrMapping.lean
    fi
    "$lean" -DwarningAsError=true -Dlinter.deprecated=false -o "$mod.olean" "$mod.lean"
done

# Keep the production code in each slice. The writer takes layout facts
# from small stand-ins and keeps the distinction between success and error.
src="$root/crates/bald-output-dyn-relocs/src/lib.rs"
{
    sed -n '/^struct RelrSlots {$/,/^#\[cfg(kani)\]$/{ /^#\[cfg(kani)\]$/!p; }' "$src"
    # Use the production conversion from the transparent FileOffset newtype.
    sed -n '/^impl TryFrom<FileOffset> for usize {$/,/^}/p' "$root/crates/bald-address-domains/src/lib.rs"
    cat <<'RS'
#[derive(Copy, Clone)]
pub struct FileOffset(pub u64);
pub struct Section { pub offset: FileOffset, pub size: u64, pub nobits: bool }
impl Section { fn is_nobits(&self) -> bool { self.nobits } }
pub struct Arch(pub u64);
impl Arch { fn word_size(&self) -> u64 { self.0 } }
pub struct Layout<'a> { pub outsecs: &'a [Section], pub arch: Arch }
pub struct Dynamic { pub relr_dyn_sec: Option<usize> }
pub struct Settled<'a>(pub &'a [u64]);
impl<'a> Settled<'a> { fn words(self) -> &'a [u64] { self.0 } }
macro_rules! bail { ($($arg:tt)*) => { return Err(()) } }
pub fn section(out: &mut [u8], layout: Layout<'_>, dynamic: Dynamic,
    words: Option<Settled<'_>>) -> Result<(), ()> {
RS
    sed -n '/^    let Some(relr_sec) = dynamic.relr_dyn_sec/,/^}/p' "$src"
} > relr_writer.rs

# The Arch constructor and compile-time layout assertions are outside the
# decision. Instantiate the generic entry point on the production Vec<u64>.
{
    sed -e '/^use bald_elf_types::Arch;/d' -e '/^    pub const fn of(arch: Arch)/,/^    }$/d' \
        -e '/^const _: () = {/,/^};/d' -e '/^#\[cfg(kani)\]/,$d' \
        "$root/crates/bald-layout-records/src/relr.rs" | sed '/^    #\[inline\]$/ {N;/\n$/d;}'
    cat <<'RS'
pub fn actual(hint: &mut u64, table: Option<ReservedTable<Vec<u64>>>, size: EntrySize, others: bool) -> RelrPass<Vec<u64>> {
    settle(hint, table, size, others)
}
RS
} > layout.rs

elf="$root/crates/bald-elf-replace-elf/src/lib.rs"
img="$root/crates/bald-elf-replace-image/src/lib.rs"
# Keep the production Deref, program header and dynamic scan paths.
# Supply only the fields used by this reader, omitting caches, unrelated
# sections and the admission checks for other parts of the linker.
{
    echo 'mod bald_elf_types {'
    sed -n -E '/^pub const (PT_LOAD|PT_DYNAMIC|DT_NULL|DT_RELR|DT_RELRSZ):/p' "$root/crates/bald-elf-types/src/lib.rs"
    echo '}'
    sed -n '/^pub struct Segment {/,/^}/p' "$elf"
    cat <<'RS'
use bald_elf_types::{DT_RELR, DT_RELRSZ};
pub struct Elf<'a> { segments: Vec<Segment>, data: &'a [u8] }
pub struct ParsedImage<'a> { elf: Elf<'a>, dynamic: Option<Dynamic> }
impl Elf<'_> {
RS
    sed -n '/^    pub fn offset_of(/,/^    }/p' "$elf"
    echo '}'
    sed -n '/^pub struct Rela {/,/^}/p' "$elf"
    echo '#[derive(Clone, Copy)]'
    sed -n '/^pub struct Dyn {/,/^}/p; /^pub fn span(/,/^}/p' "$elf"
    sed -n '/^pub struct Dynamic {/,/^}/p; /^impl Dynamic {/,/^}/p' "$img"
    sed -n '/^struct Bitmap {/,/^pub fn relatives(/p; /^pub fn relatives(/,/^}/ { /^pub fn relatives(/!p; }' \
        "$root/crates/bald-elf-replace-relr/src/lib.rs"
    echo "pub struct Image<'a> { parsed: ParsedImage<'a> }"
    sed -n '/^impl.*std::ops::Deref for Image/,/^}/p' "$img"
    echo 'use bald_elf_types::{PT_DYNAMIC, DT_NULL};'
    sed -n -E '/^pub fn u(16|32|64)_at\(/,/^}/p; /^pub const (DYN_SIZE|SEGMENT_SIZE):/p; /^impl Segment \{/,/^    }/p' "$elf"
    echo '}'
    echo "pub fn scan(elf: &Elf, data: &[u8]) -> Result<Option<Dynamic>, &'static str> {"
    sed -n '/^        let dynamic = elf$/,/transpose()?/p' "$img"
    echo '    Ok(dynamic) }'
    # Lift phnum from the Header initializer into a local. Leave the range,
    # checked offsets and short-circuiting collect intact.
    echo 'pub fn headers(data: &[u8]) -> Option<Vec<Segment>> {'
    sed -n '/^        let phoff = u64_at(data, 32)?;/p
        /phnum: usize::from(u16_at(data, 56)?),/s/phnum: \(.*\),/let phnum = \1;/p
        /^        let phoff = usize::try_from(phoff)/,/collect::<Option<Vec<_>>>()?/p' "$elf" |
        sed 's/header.phnum/phnum/'
    echo '    Some(segments) }'
} > decode.rs

extract() {
    local crate=$1 module=$2
    shift 2
    "$fork/charon/bin/charon" rustc --preset=aeneas --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$crate" --crate-type lib --edition 2024 -A dead_code -C overflow-checks="$mode" \
        "$out/$crate.rs"
    "$fork/bin/aeneas" -backend lean -sequential -no-progress-bar -abort-on-error "$@" "$crate.llbc"
    "$lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
}

for mode in no yes; do
    echo "Checking RELR with overflow-checks=$mode"
    mkdir -p "$out/$mode/BaldElfRelr"
    cd "$out/$mode"
    export LEAN_PATH="$PWD:$out:$libs"
    "$fork/charon/bin/charon" rustc --preset=aeneas --dest-file "$PWD/bald_elf_relr.llbc" -- \
        --crate-name bald_elf_relr --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        "$root/crates/bald-elf-relr/src/lib.rs"
    "$fork/bin/aeneas" -backend lean -split-files -sequential -no-progress-bar -abort-on-error \
        -dest BaldElfRelr bald_elf_relr.llbc

    # The crate also has unrelated formatting and hashing declarations.
    # Check below that none of these externals enter the proofs.
    for mod in TypesExternal Types FunsExternal Funs; do
        if [[ $mod == *External ]]; then
            template="BaldElfRelr/${mod}_Template.lean"
            [[ -f $template ]] || continue
            cp "$template" "BaldElfRelr/$mod.lean"
        fi
        "$lean" -DwarningAsError=true -o "BaldElfRelr/$mod.olean" "BaldElfRelr/$mod.lean"
    done
    extract layout Layout
    extract relr_writer RelrWriter
    # Bitmap implements Iterator. Keep only the fields modeled by the Lean trait.
    extract decode Decode -filter-trait-methods -checks
    : > audit.log
    for mod in RelrWindow RelrEncode RelrLayout RelrWrite RelrFile RelrPublish RelrLoad \
        RelrBits RelrCursor RelrWords RelrTable RelrDecode RelrReopen \
        RelrLookup RelrImage RelrCollect RelrRelatives \
        RelrFields RelrHeaders RelrDynamic RelrColdRead RelrReaderBytes RelrReaderTags RelrRestart RelrCheckpoint; do
        cp "$root/verification/aeneas/$mod.lean" .
        "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a audit.log
    done
    for name in pending sort bitmap fillPairs fill encodeSites rejectOdd settleTable \
        writeStep writeAll admission skipped writeFile onePass publication readPublished settledLoader \
        decodeTotal decodeExact decodeSpec decodeBudget decodePeakAttained decodePublished \
        tableLookup relativeRecords restartTable restartRecords checkpointTable; do
        grep -Fxq "'Relr.Extracted.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
    for name in Relr.Extracted.Reader.coldRead Relr.Extracted.Reader.reopen; do
        grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
    for name in decode table relatives; do
        grep -Fxq "'decode.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
done

#!/usr/bin/env bash
# Check the RELR encoder, settlement, writer, reader and editor in both overflow modes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
pin=752ce3652868195f447dd3fef71da563ea28c021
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
for mod in RelrCodec RelrStoreCore RelrHistory RelrScan RelrDecodeBounds RelrMapping RelrReaderSpec \
    RelrStoreReads RelrDualCompact RelrSparseBytes RelrSparseIndices RelrSparsePlan; do
    cp "$root/verification/$mod.lean" .
    if [[ $mod == RelrMapping ]]; then
        # Lean 4.36 renamed this lemma. Only its two proof references change.
        sed -i 's/List.find?_eq_some\./List.find?_eq_some_iff_append./g' RelrMapping.lean
    elif [[ $mod == RelrSparseBytes ]]; then
        # Lean 4.36 calls List.bind and its two lemmas flatMap.
        sed -i 's/xs\.bind wire/xs.flatMap wire/;s/List\.bind_/List.flatMap_/g' RelrSparseBytes.lean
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
    echo '#[derive(Clone, Copy)]'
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

    # Retain the production queue operation and Area accessors. Only the
    # byte queue is touched by the editor. Lift the edit module to this
    # scope so the extracted Table methods share the reader's types.
    relr="$root/crates/bald-elf-replace-relr/src"
    echo '#[derive(Clone, Copy)]'
    sed -n '/^pub struct Area {/,/^}/p; /^impl Area {$/p
        /^    pub const fn vaddr(/,/^    pub const fn end(/{ /^    pub const fn end(/!p; }
        /^    pub fn with_used(/,/^    }/p' "$root/crates/bald-elf-replace-spans/src/cursor.rs"
    echo '}'
    echo 'pub struct Writes { bytes: Vec<(u64, Vec<u8>)> } impl Writes {'
    sed -n '/^    pub fn put(/,/^    }/p' "$elf"
    echo '}'
    echo 'pub struct State {'
    sed -n -E '/^    pub (code|rodata|data|relr): Area,$/p' "$root/crates/bald-elf-replace-state/src/lib.rs"
    echo '}'
    sed -n '/^pub type Extent =/p; /^fn offset(/,/^}/p; /^fn without_table(/,/^}/p
        /^fn packable(/,/^}/p; /^fn retained(/,/^}/p
        /^enum Route/,/^}/p; /^fn route/,/^}/p' "$relr/lib.rs"
    sed '/^use super::/d; /^\/\/\/ Observe the appended/,$d; s/pub(super) fn rewrite/pub fn rewrite/' "$relr/edit.rs"
    sed -n '/^pub fn rewrite(/,/^}/p' "$relr/lib.rs"

    # The identity gate, checked file spans and mapped-write guard.
    echo 'pub fn identify(data: &[u8]) -> Option<()> {'
    sed -n '/^        if data.get(\.\.4)/,/^        }/p' "$elf"
    echo 'Some(()) }'
    sed -n '/^pub fn range_end(/,/^}/p; /^pub fn array_end(/,/^}/p' "$root/crates/bald-binary-read/src/lib.rs"
    sed -n '/^fn write_fits(/,/^}/p' "$elf"

    # Whole-table RELA ordering and row encoding. Specialize Le::put_at
    # to the two 8-byte little-endian primitives used by Rela::encode.
    sed -n '/^struct Ordered</,/^}/p; /^impl.* Ordered</,/^}/p' "$root/crates/bald-elf-replace-tables/src/lib.rs"
    # The Lean lookup adapter uses these ELF64 ABI constants.
    types="$root/crates/bald-elf-types/src/lib.rs"
    grep -Fxq 'pub const DT_RELA: i64 = 7;' "$types"
    grep -Fxq 'pub const DT_RELASZ: i64 = 8;' "$types"
    grep -Fxq 'pub const DT_RELACOUNT: i64 = 0x6fff_fff9;' "$types"
    echo 'pub const RELA_SIZE: usize = 24;'
    echo 'impl Rela {'
    sed -n '/^    pub fn encode(self) -> \[u8; RELA_SIZE\]/,/^    }/p' "$elf" |
        sed 's/Le::put_at::<u64>/put_unsigned/g;s/Le::put_at/put_signed/g'
    echo '}'
    endian="$root/crates/bald-binary-read/src/endian.rs"
    grep -Fxq 'pub type Le = Order<false>;' "$endian"
    body=$(sed -n '/^    fn put_at<T: Int>(/,/^    }$/p' "$endian" |
        sed '1d;$d;s/^ *//;s/T::SIZE/8/g;s/v.to_bytes(Self::ENDIAN).as_ref()/\&v.to_le_bytes()/g')
    for ty in unsigned signed; do
        if [[ $ty == unsigned ]]; then scalar=u; else scalar=i; fi
        echo "fn put_$ty(b: &mut [u8], at: usize, v: ${scalar}64) {"
        echo "$body }"
    done

    tables="$root/crates/bald-elf-replace-tables/src"
    sparse="$tables/in_place.rs"
    # Instantiate the actual extent macro using the same wrapper as Kani.
    echo 'use self::RELA_SIZE as SIZE;'
    sed -n '/^macro_rules! table_extent {/,/^}/p' "$sparse" | sed 's/bald_elf_replace_elf::span/span/'
    sed -n '/^fn extent(/,/^}/p' "$tables/proofs/compact.rs"

    # Lift the arithmetic across iterator boundaries. Lengths are supplied
    # by the list model of the parallel filter and stable partition.
    echo 'fn sparse_shape(split: usize, holes: usize, coming: usize) -> (usize, usize) {'
    sed -n '/let \$relatives = /p; /let filled = /p' "$sparse" | sed 's/\$//g;s/\.len()//g'
    echo '(relatives, filled) }'

    # Observe the exact transfers before serialization, as in the Kani
    # harness. Start with an empty log and retain the order of every put.
    sed -n '/^macro_rules! fill_relatives {/,/^}/p' "$sparse"
    cat <<'RS'
fn sparse_fill(old: &[Rela], holes: Vec<usize>, coming: Vec<Rela>) -> Option<(usize, Vec<(usize, Rela)>)> {
    let split = old.len();
    let record = |i: usize| old.get(i).copied();
    let mut log = Vec::new();
    fill_relatives!(split, holes, coming, record, |i: usize, r: &Rela| log.push((i, *r)), relatives);
    Some((relatives, log))
}
RS
    echo 'fn sparse_size(relatives: usize, others: usize) -> u64 {'
    sed -n '/^    let size = /p' "$sparse" | sed 's/others.len()/others/'
    echo 'size }'
    echo 'fn sparse_slot(area: Area, at: usize) -> u64 {'
    sed -n 's/.*writes.put(\(area.offset().*\), record.encode().*/\1/p' "$sparse"
    echo '}'
    echo 'fn sparse_tail(area: Area, relatives: usize) -> u64 {'
    sed -n 's/^    writes.put(\(area.offset().*\), bytes);/\1/p' "$sparse"
    echo '}'
    sed -n '/^pub const GONE:/p; /^pub fn renumbered(/,/^}/p' "$root/crates/bald-elf-replace-dynsym/src/lib.rs"

    # Extract the checkpoint and the caller's actual fallback edge. Abstract
    # in_place as a lazy callback returning its result and the entire queue.
    # On success observe the selected table before the tag setters.
    # Keep both row tests, supplying symbol and set lookups as callbacks.
    src="$tables/lib.rs"
    cat <<'RS'
struct Trial<T> { bytes: Vec<T> }
struct TrialPlan { template: Option<()> }
fn choose<T, U>(exports: Option<()>, plan: TrialPlan, mut writes: Trial<T>,
    probe: impl FnOnce() -> (Option<(U, u64)>, Vec<T>)) -> (Option<(U, u64)>, Trial<T>) {
RS
    sed -n '/^    let made = writes.bytes.len();/,/^    if let Some((updated, relative)) = changed {/p' "$src" |
        sed 's/in_place(par, image, state, \&in_old, \&new, writes)/{ let (result, staged) = probe(); writes.bytes = staged; result }/'
    grep -Fxq '        return Ok((Some(LoadedTable::from_area(state.rela_dyn, size)), relr));' "$src"
    echo '        return (Some((updated, relative)), writes);'
    sed -n '/^        return Ok((Some(LoadedTable::from_area(state.rela_dyn, size)), relr));$/,/^    writes.bytes.truncate(made);$/ {
        /return Ok/d
        p
    }' "$src"
    echo '    (None, writes) }'
    echo 'struct Sym {'
    sed -n '/^pub struct Symbol {/,/^}/ { /^    pub shndx:/p; }' "$elf"
    echo '}'
    cat <<'RS'
fn keep_row(r: &Rela, exports: Option<()>, plan: TrialPlan, relax: bool, thread_offset: u32,
    in_old: impl Fn(u64) -> bool, unbound: impl Fn(u32) -> bool, symbol: impl Fn(u32) -> Option<Sym>,
    slot: impl Fn(u64) -> bool) -> bool {
RS
    sed -n '/^    let unimported = /p; /^    let unread = /,/^    let kept = /p' "$src" |
        sed 's/|e| e.unimported.contains(\&sym)/|_| unbound(sym)/
            s/image.tls_calls == bald_elf_replace_elf::TlsCalls::Relax/relax/
            s/kinds.thread_offset/thread_offset/
            s/symbols.get(r.sym as usize)/symbol(r.sym)/
            s/plan.thread_slots.contains(\&r.offset)/slot(r.offset)/'
    grep -Fxq '    let mut records: Vec<Rela> = current.into_iter().filter(kept).collect();' "$src"
    echo '    kept(r) }'
    echo 'fn keep_symbol(renumbered: Option<&[u32]>, record: &Rela) -> bool {'
    sed -n '/^    let removed =/,/^    records.retain/p' "$src" | sed 's/bald_elf_replace_dynsym::GONE/GONE/;s/records.retain(|record| \(.*\));/\1/'
    echo '}'

    tls="$root/crates/bald-elf-replace-tls/src/lib.rs"
    sed -n -E '/^pub const R_(X86_64_(DTPMOD64|DTPOFF64|TPOFF64)|AARCH64_(TLS_TPREL64|TLSDESC)|RISCV_TLS_(DTPMOD64|DTPREL64|TPREL64)):/p' "$types"
    echo '#[derive(Clone,Copy)]'
    sed -n '/^pub enum Machine {/,/^}/p' "$root/crates/bald-elf-replace-arch/src/lib.rs"
    echo '#[derive(Clone,Copy)]'
    sed -n '/^pub struct Own {/,/^}/p' "$tls"
    echo '#[derive(Clone,Copy,PartialEq)]'
    sed -n '/^enum SlotKind {/,/^}/p' "$tls"
    echo '#[derive(Clone,Copy,PartialEq)]'
    sed -n '/^enum Change {/,/^}/p; /^impl Own {/,/^}/p; /^pub fn refill(/,/^}/p; /^fn told(/,/^}/p' "$tls"
    # Local TLS row edits and the addend address of an out-of-line edit.
    sed -n '/^enum SlotEdit {/,/^}/p; /^fn matches_slot(/,/^}/p; /^fn edit_slot(/,/^}/p; /^fn lazy_offset(/,/^}/p' "$tls"
    echo '#[derive(Clone,Copy)]'
    sed -n '/^pub enum Refill {/,/^}/p; /^fn slot_key(/,/^}/p; /^enum Choice {/,/^}/p;
        /^fn choose_slot(/,/^}/p; /^fn remove_unused(/,/^}/p' "$tls"
    # Keep the hash and both source positions. Symbol contents play no role in sorting.
    dynsym="$root/crates/bald-elf-replace-dynsym/src/lib.rs"
    sed -n '/^struct Entry {/,/^}/ { /symbol: /d; p; }
        /^fn map_exports(/,/^}/p; /^fn symbol_indices(/,/^}/p' "$dynsym"
    echo 'fn order_exports(entries: &mut [Entry], buckets: u32) {'
    sed -n '/^            entries.sort_by_key(/s/shape.buckets/buckets/p' "$dynsym"
    echo '}'
    # Extract one iteration up to the export path. The name lookup supplies
    # membership in the withdrawal list, or None for a malformed name.
    sed -n '/^pub const SHN_UNDEF:/p' "$types"
    echo 'struct ImportSymbol {'
    sed -n '/^pub struct Symbol {/,/^}/ { /^    pub shndx:/p; /^    pub value:/p; }' "$elf"
    cat <<'RS'
}
enum Import { Export, Stay(usize), Gone(u32) }
fn classify(symbol: &ImportSymbol, i: usize, first: Option<u32>, hashed: Option<usize>,
    withdrawn: Option<bool>) -> Result<Import, String> {
RS
    sed -n '/^        let canonical = symbol.value/,/^        hashed.get_or_insert(i);/p' "$dynsym" |
        sed 's/string(names, symbol.name)/withdrawn/
            s/unimported.iter().any(|goes| goes == name)/name/
            s/gone.push(\(.*\))/return Ok(Import::Gone(\1))/
            s/stay.push(\(.*\))/return Ok(Import::Stay(\1))/
            /^            continue;$/d
            s/hashed.get_or_insert(i);/Ok(Import::Export)/'
    echo '}'
} > decode.rs

# A single extraction links EditPlan::finish to the same encode definition
# as the encoder proofs. Keep lib.rs and all its submodules intact.
cp -R "$root/crates/bald-elf-relr/src" encoder
mv decode.rs encoder/decode.rs
printf '\nextern crate self as bald_elf_relr;\npub mod decode;\n' >> encoder/lib.rs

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
        -A dead_code "$out/encoder/lib.rs"
    "$fork/bin/aeneas" -backend lean -split-files -sequential -no-progress-bar -abort-on-error \
        -filter-trait-methods -checks -dest BaldElfRelr bald_elf_relr.llbc

    # The crate also has unrelated formatting and hashing declarations.
    # Check below that none of these externals enter the proofs.
    for mod in TypesExternal Types FunsExternal Funs; do
        if [[ $mod == *External ]]; then
            template="BaldElfRelr/${mod}_Template.lean"
            [[ -f $template ]] || continue
            if [[ $mod == FunsExternal ]]; then
                # Keep only the unrelated hash declaration. Supply local
                # contracts for ordering, vector operations and slice searches.
                sed '/^axiom Isize.Insts.CoreHashHash.hash/{n;q;}' "$template" > "BaldElfRelr/$mod.lean"
                cat "$root/verification/aeneas/"Relr{Ordering,Plan}Std.lean >> "BaldElfRelr/$mod.lean"
            else
                cp "$template" "BaldElfRelr/$mod.lean"
            fi
        fi
        "$lean" -DwarningAsError=true -o "BaldElfRelr/$mod.olean" "BaldElfRelr/$mod.lean"
    done
    extract layout Layout
    extract relr_writer RelrWriter
    : > audit.log
    for mod in RelrWindow RelrEncode RelrLayout RelrWrite RelrFile RelrPublish RelrLoad \
        RelrBits RelrCursor RelrWords RelrTable RelrDecode RelrReopen \
        RelrLookup RelrImage RelrCollect RelrRelatives \
        RelrFields RelrHeaders RelrDynamic RelrColdRead RelrReaderBytes RelrReaderTags RelrRestart RelrCheckpoint \
        RelrEditBytes RelrEditPublish RelrEditFinish RelrEditRoute RelrEditLoop RelrEdit RelrEditRestart \
        RelrEditAbsent RelrEditOffset RelrRewrite RelrSave RelrReplay RelrBounds RelrIdentity \
        RelrOrder RelrWire RelrResidual RelrMapped RelrSections \
        RelrSparseBounds RelrSparseIter RelrSparseLoops RelrSparseFill \
        RelrSparseWrite RelrSparseResult RelrChanges RelrCaller RelrSlot RelrRefills RelrIndex RelrSelection RelrRetell RelrMixed; do
        cp "$root/verification/aeneas/$mod.lean" .
        "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a audit.log
    done
    for name in pending sort bitmap fillPairs fill encodeSites rejectOdd settleTable \
        writeStep writeAll admission skipped writeFile onePass publication readPublished settledLoader \
        decodeTotal decodeExact decodeSpec decodeBudget decodePeakAttained decodePublished \
        tableLookup relativeRecords restartTable restartRecords checkpointTable rewriteTable restartEdit rewriteFile replayEdits \
        mappedBounds arrayBounds elfIdentity orderedRows encodeRow residualWrites mappedStore sectionBounds \
        sparseAdmission sparseTransfers sparseStage sparseWrites sparseResult Changes.symbolEq Changes.payloadEq \
        Changes.checkpoint Changes.bypass Changes.keepSymbolEq Changes.rowTestEq \
        Changes.Refills.chooseEq Changes.Refills.releaseEq Changes.Refills.buildEq \
        Changes.Selection.orderEq Changes.Selection.classifyEq Changes.Selection.collectEq Changes.Selection.buildEq \
        Changes.localEditEq Changes.slotEq Changes.retellEq Changes.Indices.buildEq Changes.rebuildEq Mixed.routeEq \
        Mixed.lookupEq Mixed.readEncoded Mixed.replay; do
        grep -Fxq "'Relr.Extracted.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
    for name in Relr.Extracted.Reader.coldRead Relr.Extracted.Reader.reopen; do
        grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
    for name in decode table relatives Table.rewrite rewrite; do
        grep -Fxq "'bald_elf_relr.decode.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
    done
done

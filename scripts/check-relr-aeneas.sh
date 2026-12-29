#!/usr/bin/env bash
# Check RELR and mixed RELR/RELA replay in both overflow modes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/scripts/aeneas-fault-lanes.sh"
fork=$(cd "$1" && pwd)
# The commit of kevinheavey/aeneas that all scripts use. They read it from here.
# shellcheck disable=SC2034
pin=92fc2af12b16302d8c5e095fd0c4f544a229aad3
"$root/scripts/check-aeneas-build.sh" "$fork"

# Resolve the fork's Lean environment before leaving the Lake project.
cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
init_mods=(RelrCodec RelrStoreCore RelrHistory RelrPublished RelrScan RelrDecodeBounds RelrMapping RelrReaderSpec
    RelrStoreReads RelrDualCompact RelrSparseBytes RelrSparseIndices RelrSparsePlan
    DynTargets DynWireMir DynBackendMir DynBackendAuthMir)
for mod in "${init_mods[@]}"; do
    cp "$root/verification/$mod.lean" .
done
python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "${LEAN_NUM_THREADS:-3}" \
    --flag=-DwarningAsError=true "${init_mods[@]}"

# Keep the production code in each slice. The writer takes layout facts
# from small stand-ins and keeps the distinction between success and error.
# ImageMut becomes the byte slice it wraps: indexing either by a range checks
# the same bounds and borrows the same bytes.
src="$root/crates/bald-output-dyn-relocs/src/lib.rs"
{
    sed -n '/^struct RelrSlots {$/,/^\/\/\/ Authentication records are outside/{ /^\/\/\/ Authentication/!p; }' "$src"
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
} | sed "s/&mut ImageMut<'_>/\&mut [u8]/" > relr_writer.rs

# Extract the actual in-place field operation and the complete-word loop
# used in each batch. The parallel scheduler stays outside the translation.
sed -n '/^fn flip<const N: usize>(/,/^}/p; /^    fn words<const N: usize>(/,/^    }$/p' \
    "$root/crates/bald-elf-byteorder/src/lib.rs" |
    sed -E 's/^    fn words/pub fn words/;s/^fn flip/pub fn flip/' > flip.rs

# Keep the actual ELF target classification and EntrySize constructor. Only
# the compile-time layout assertions are excluded.
{
    sed -e '/^const _: () = {/,/^};/d' \
        "$root/crates/bald-layout-records/src/relr.rs"
    echo 'mod bald_elf_types {'
    sed -n '/^pub enum Arch {$/,/^}/p' "$root/crates/bald-elf-types/src/lib.rs"
    echo 'impl Arch {'
    sed -n -E '/^    pub const fn (is_32bit|word_size)\(/,/^    }$/p' "$root/crates/bald-elf-types/src/lib.rs"
    echo '} }'
    cat <<'RS'
pub fn actual(hint: &mut u64, table: Option<ReservedTable<Vec<u64>>>, size: EntrySize, others: bool) -> RelrPass<Vec<u64>> {
    settle(hint, table, size, others)
}
RS
    # The pair tests settle a borrowed payload before choosing writer padding.
    echo 'pub fn borrowed(arch: Arch, words: &[u64]) -> Option<SettledTable<&[u64]>> {'
    sed -n '/^    let size = EntrySize::of(arch);$/,/^    let RelrPass::Ready(table) = settle/p' \
        "$root/crates/bald-output-dyn-relocs/tests/support/mod.rs"
    echo '    table'
    echo '}'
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
    # Keep the workspace reader implementations, including the macro's
    # type/byte-order pairs. The shared slice also feeds the RELA POD model.
    binary="$root/crates/bald-binary-read/src/lib.rs"
    echo 'use self as bald_binary_read;'
    sed -n '/^pub fn slice(/,/^}/p; /^pub fn slice_u64(/,/^}/p; /^macro_rules! endian_readers {/,/^}/p' "$binary"
    sed -n -E '/^endian_readers! \{/,/^}/ { /^endian_readers!|^    read_u(16|32|64)_le,|^}/p; }' "$binary"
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
    sed -n '/^pub fn range_end(/,/^}/p; /^pub fn array_end(/,/^}/p' "$binary"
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

    echo 'impl Segment {'
    sed -n '/^    pub fn encode(self) -> \[u8; SEGMENT_SIZE\]/,/^    }/p' "$elf" |
        sed 's/Le::put_at::<u64>/put_unsigned/g;s/Le::put_at::<u32>/put_header/g'
    echo '}'
    echo 'fn put_header(b: &mut [u8], at: usize, v: u32) {'
    sed -n '/^    fn put_at<T: Int>(/,/^    }$/p' "$endian" |
        sed '1d;$d;s/^ *//;s/T::SIZE/4/g;s/v.to_bytes(Self::ENDIAN).as_ref()/\&v.to_le_bytes()/g'
    echo '}'

    tables="$root/crates/bald-elf-replace-tables/src"
    # The in-place writer and its two macros, cut from the crate root so the
    # patterns below see only that region.
    sparse="$out/in_place.rs"
    awk '/^macro_rules! table_extent \{/ { on = 1 } on { print } on && /^fn in_place\(/ { body = 1 } body && /^\}$/ { exit }' "$tables/lib.rs" >"$sparse"
    # Instantiate the actual extent macro in a minimal wrapper.
    echo 'use self::RELA_SIZE as SIZE;'
    sed -n '/^macro_rules! table_extent {/,/^}/p' "$sparse" | sed 's/bald_elf_replace_elf::span/span/'
    cat <<'RS'
fn extent(data: &[u8], area: Area, tagged: (u64, u64), count: Option<u64>) -> Option<(usize, usize)> {
    table_extent!(data, area, tagged, count, table, total, split);
    Some((total, split))
}
RS

    # Lift the arithmetic across iterator boundaries. Lengths are supplied
    # by the list model of the parallel filter and stable partition.
    echo 'fn sparse_shape(split: usize, holes: usize, coming: usize) -> (usize, usize) {'
    sed -n '/let \$relatives = /p; /let filled = /p' "$sparse" | sed 's/\$//g;s/\.len()//g'
    echo '(relatives, filled) }'

    # Observe the exact transfers before serialization. Start with an
    # empty log and retain the order of every put.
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
    sed -n '/^pub const GONE:/p; /^pub fn renumbered(/,/^}/p' "$root/crates/bald-elf-replace-unbind/src/lib.rs"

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
    sed -n '/^    let unimported = /p; /^    let unread = /,/^    let gone = /p' "$src" |
        sed 's/|e| e.unimported.contains(\&sym)/|_| unbound(sym)/
            s/image.tls_calls == bald_elf_replace_elf::TlsCalls::Relax/relax/
            s/kinds.thread_offset/thread_offset/
            s/symbols.get(r.sym as usize)/symbol(r.sym)/
            s/plan.thread_slots.contains(\&r.offset)/slot(r.offset)/'
    rows="$root/crates/bald-elf-replace-rela/src/lib.rs"
    grep -Fxq '    let mut records = bald_elf_replace_rela::whole(current, gone, retell, &new, last, renumbered)?;' "$src"
    grep -Fxq '    records.retain(|record| !gone(record));' "$rows"
    echo '    !gone(r) }'
    echo 'fn keep_symbol(renumbered: Option<&[u32]>, record: &Rela) -> bool {'
    grep -Fxq '        Some(index) => renumber(records, index),' "$rows"
    echo '    match renumbered { None => true, Some(index) => {'
    sed -n 's/^    records.retain(|record| \(index.get(.*\));$/\1/p' "$rows"
    echo '} } }'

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
            s/goes.contains(name)/name/
            s/gone.push(\(.*\))/return Ok(Import::Gone(\1))/
            s/stay.push(\(.*\))/return Ok(Import::Stay(\1))/
            /^            continue;$/d
            s/hashed.get_or_insert(i);/Ok(Import::Export)/'
    echo '}'
    # Keep the four-byte GNU hash loop and the tail loop. Model memchr by
    # the position of the first requested byte in a fresh slice iterator.
    sed -n '/^pub fn gnu_hash(/,/^}/p' "$root/crates/bald-elf-hash/src/lib.rs" | sed 's/\bname\b/data/g'
    echo 'fn find_byte(b: u8, s: &[u8]) -> Option<usize> { s.iter().position(|x| *x == b) }'
    sed -n '/^pub fn string(/,/^}/p' "$elf" | sed 's/memchr::memchr/find_byte/'

    # The Lean driver supplies name-set membership and models the two
    # insertion paths. Check the inputs to those paths against rewrite.
    for binding in \
        'let name = string(names, symbol.name).ok_or("an exported name is malformed")?;' \
        'Some((*hashes.get(i.checked_sub(*first)?)?, retired.get(&i).copied()))' \
        'present.insert(name);' '(bald_elf_hash::gnu_hash(name), name)' \
        'entries.push(Entry { numbered: None, old: Some(i), symbol: *symbol, hash: stored });' \
        'entries.push(Entry { numbered: None, old: Some(i), symbol, hash: stored });' \
        'let (first, hashes) = hash::stored(image.elf.bytes(image.elf.find(NAMES[2])?)?, count)?;' \
        'for &name in &exports.retired {' 'if let Some(at) = image.exported(name).ok()? {' \
        'retired.insert(at, name);' \
        'exports.defined.iter().filter(|(name, _)| exports.added.is_some_and(|added| added.contains(name)))' \
        'defined.map(|(name, _)| image.exported(name).ok()).collect::<Option<Vec<_>>>()?;' \
        'let had = || told.as_ref().is_some_and(|_| image.exported(name) != Ok(None));' \
        'let numbered = exports.numbered.iter().position(|numbered| numbered == name);' \
        'hash: bald_elf_hash::gnu_hash(name),'; do
        grep -Fq "$binding" "$dynsym" || { echo "Unexpected export projection at $binding" >&2; exit 1; }
    done
    # A resized definition retains its old source position.
    echo 'fn keep_export(unexported: bool, retired: bool, defined: Option<()>, adding: bool, unused: bool) -> bool {'
    sed -n '/^pub fn rewrite(/,$p' "$dynsym" |
        sed -n '/^        if unexported.contains(name)/,/^        entries.push(Entry { numbered: None, old: Some(i), symbol, hash: stored });/p' |
        sed 's/unexported.contains(name)/unexported/
            s/exports.retired.contains(name)/retired/
            s/defined.get(name)/defined/
            s/exports.added.is_some()/adding/
            s/exports.unused.contains(name)/unused/
            /removed.push(name.to_vec());/d
            s/continue;/return false;/
            /Some(now) => {/,/^                }$/c\                Some(()) => {}
            /entries.push(Entry/d'
    echo '    true }'
    echo 'fn add_export(added: bool, had: bool, fresh: bool) -> bool {'
    sed -n '/^        if exports.added.is_some_and.*present.insert(name) {$/p' "$dynsym" |
        sed 's/^        if //;s/exports.added.is_some_and(|added| added.contains(name))/added/;s/had()/had/;s/present.insert(name) {$/fresh/'
    echo '}'

    # Read the GNU hash header and recover the low bit replaced by the
    # end-of-chain flag. Split the fixed two-element find into its candidates
    # and its predicate. Lean checks the candidates in Rust iteration order.
    cache="$root/crates/bald-elf-replace-dynsym/src/hash.rs"
    # Guard the offsets and loop bindings supplied by the Lean driver.
    for binding in \
        'let (first, buckets) = (shape.first as usize, 16 + shape.filter_words as usize * 8);' \
        'let chains = buckets + shape.buckets as usize * 4;' \
        'let mut hashes = vec![0; count.checked_sub(first)?];' \
        'for bucket in 0..shape.buckets {' 'while at != 0 {' \
        'let mut at = u32_at(table, buckets + bucket as usize * 4)? as usize;' \
        'let chain = u32_at(table, chains + at.checked_sub(first)? * 4)?;' \
        '*hashes.get_mut(at - first)? = hash;' 'found += 1;'; do
        grep -Fq "$binding" "$cache" || { echo "Unexpected hash projection at $binding" >&2; exit 1; }
    done
    for binding in \
        'let (buckets, first, filter) = (word(0)? as usize, word(4)? as usize, word(8)? as usize * 8);' \
        'let wanted = bald_elf_hash::gnu_hash(name);' \
        'let mut at = word(16 + filter + (wanted as usize).checked_rem(buckets)? * 4)? as usize;'; do
        grep -Fq "$binding" "$elf" || { echo "Unexpected lookup projection at $binding" >&2; exit 1; }
    done
    sed -n '/^pub struct Shape {/,/^}/p; /^impl Shape {/,/^    }$/p' "$cache"
    echo '}'
    echo 'fn hash_pair(chain: u32) -> (u32,u32) {'
    sed -n 's/^ .*let hash = \[\(.*\)\].into_iter().find(.*$/(\1)/p' "$cache"
    echo '}'
    echo 'fn in_bucket(hash: u32, buckets: u32, bucket: u32) -> bool {'
    sed -n 's/^ .*\.find(|hash| \(.*\))?;$/\1/p' "$cache" | sed 's/shape.buckets/buckets/'
    echo '}'
    echo 'fn cacheable(shape: &Shape) -> bool {'
    sed -n 's/^ .*Shape::read(table).filter(|shape| \(.*\))?;$/\1/p' "$cache"
    echo '}'
    echo 'fn covered(found: usize, len: usize) -> bool {'
    sed -n 's/^    (\(found .*\)).then_some.*$/\1/p' "$cache" | sed 's/hashes.len()/len/'
    echo '}'
    echo 'fn advance(chain: u32, at: usize) -> usize {'
    sed -n 's/^            at = \(if chain .*\);$/\1/p' "$cache"
    echo '}'
    # The callbacks supply a chain word and a name comparison at the
    # current symbol index. Preserve the production lookup loop and its
    # distinction between no match, one match and a required scan.
    cat <<'RS'
fn walk(mut at: usize, first: usize, wanted: u32,
        word: impl Fn(usize) -> Option<u32>, symbol: impl Fn(usize) -> Option<bool>) -> Option<Option<usize>> {
RS
    sed -n '/^fn lookup(hash:/,/^}/p' "$elf" |
        sed -n '/^    let mut found = None;/,$p' |
        sed 's/word(16 + filter + buckets \* 4 + (at - first) \* 4)/word(at)/
            s/Symbol::read(symbols, at \* SYMBOL_SIZE)/symbol(at)/
            s/string(names, symbol.name) == Some(name)/symbol/'

    # Elf::symbols visits the complete entries in index order. Extract its
    # count and read closure, including the extended section index lookup.
    # Both callers must read that same table from this image, including
    # when decoding it fails. The cache starts empty on each parse.
    grep -Fq 'dynamic_symbols: RaceOnce::new(),' "$img"
    sed -n '/^    pub fn dynamic_symbols(/,/^    }$/p' "$img" |
        grep -Fq 'self.dynamic_symbols.get_or_init(par, |par| self.elf.symbols(par, self.dynsym?)).as_deref()'
    grep -Fq 'let Some(table) = image.dynsym else {' "$dynsym"
    grep -Fq 'let symbols = image.dynamic_symbols(par).ok_or(' "$dynsym"
    grep -Fq 'let symbols = image.dynamic_symbols(par).unwrap_or_default();' "$src"
    for binding in 'let table = self.bytes(index)?;' 'let mut symbols = Vec::with_capacity(count);' \
        'for i in 0..count {' 'symbols.push(read(i)?);' 'return Some(symbols);' \
        'let symbols: Vec<Symbol> = par.into_iter(0..count).map(or_note).collect();' \
        '(!failed.into_inner()).then_some(symbols)'; do
        grep -Fq "$binding" "$elf" || { echo "Unexpected symbol collection at $binding" >&2; exit 1; }
    done
    sed -n '/^pub const SYMBOL_SIZE:/p; /^pub struct Symbol {/,/^}/p' "$elf"
    sed -n '/^pub const SHN_XINDEX:/p' "$types"
    echo 'impl Symbol {'
    sed -n '/^impl Symbol {$/,/^}$/ { /^    pub fn read(/,/^    }$/p; }' "$elf"
    echo '}'
    echo 'fn symbol_count(table: &[u8]) -> usize {'
    sed -n '/^    pub fn symbols(/,/^    }$/ { s/^        let count = \(.*\);$/\1/p; }' "$elf"
    echo '}'
    echo 'fn symbol_at(table: &[u8], extended: Option<&[u8]>, i: usize) -> Option<Symbol> {'
    sed -n '/^    pub fn symbols(/,/^    }$/ { /^        let rows = /p; }' "$elf"
    sed -n '/^        let read = |i: usize| {$/,/^        };$/ {
        /^        let read =/d; /^        };/d; s/self.extended/extended/; p
    }' "$elf"
    echo '}'

    # Project Section::from_record onto the five fields used for symbol
    # lookup. Specialize the fixed-record loads to the ELF field readers.
    sed -n -E '/^pub const (SHT_DYNSYM|SHT_SYMTAB_SHNDX|SHT_NOBITS):/p' "$types"
    echo 'struct Section {'
    sed -n -E '/^pub struct Section \{/,/^}/ { /^    pub (name|kind|offset|size|link):/p; }' "$elf"
    echo '}'
    echo 'impl Section {'
    echo 'fn read(data: &[u8], at: usize) -> Option<Self> { Some(Self {'
    sed -n -E '/^    fn from_record\(row: FixedRecord<.*SECTION_SIZE>/,/^    }$/ {
        s/^            (name|kind|offset|size|link): row\.(u32|u64)_le::<([0-9]+)>\(\),$/        \1: \2_at(data, at + \3)?,/p
    }' "$elf" | sed 's/at + 0)/at)/'
    echo '}) }'
    sed -n '/^impl Section {$/,/^}$/ { /^    pub fn bytes(/,/^    }$/p; }' "$elf" |
        sed "s/pub fn bytes(self, data: \&\[u8\])/fn bytes<'a>(\&self, data: \&'a [u8])/;s/Option<\&\[u8\]>/Option<\&'a [u8]>/;s/return Some(\&\[\]);/return span(data, 0, 0);/"
    echo '}'
    # Find the same first row as the index search. Neither caller needs
    # the numeric index after selecting the row.
    echo 'fn dynsym_section(sections: &[Section]) -> Option<&Section> {'
    sed -n 's/^        let dynsym = (0\.\.elf.sections.len()).find(|\&i| elf.sections\[i\]\(.*\));$/    sections.iter().find(|s| s\1)/p' "$img"
    echo '}'
    echo 'fn extended_section(sections: &[Section]) -> Option<&Section> {'
    sed -n 's/^        let extended = \(sections.iter().find(.*)\).and_then(.*$/    \1/p' "$elf"
    echo '}'
    view="$root/crates/bald-elf64-view/src/lib.rs"
    echo 'fn name_index(encoded: u16, first_link: u32) -> usize {'
    sed -n '/^pub fn section_name_index(/,/^}/ { /^pub fn/d; s/headers.get(0).map_or(0, |first| first.u32_le::<40>() as usize)/first_link as usize/; p; }' "$view"
    # Elf::find compares at the offset that a header gives.
    echo "fn is_named(names: &[u8], section: &Section, name: &[u8]) -> bool {"
    sed -n '/^    pub fn find(/,/^    }$/ { /^            let ends = /,/^            place\.is_some_and/p; }' "$elf"
    echo '}'
    # The driver models directory traversal in order, for names without a zero byte.
    # Keep its input bindings synchronized with the production callers.
    for binding in 'let shoff = u64_at(data, 40)?;' 'if shoff == 0 { 0 } else { u16_at(data, 60)? }' \
        'let shstrndx = u16_at(data, 62)?;' 'bald_elf64_view::section_name_index(sections, shstrndx)' \
        'let names = self.sections.get(self.header.shstrndx)?.bytes(self.data)?;' \
        'if name.contains(&0) {' 'self.sections.iter().position(|section| {' \
        'self.sections.get(index)?.bytes(self.data)' 'return Some(&[]);'; do
        grep -Fq "$binding" "$elf" || { echo "Unexpected section lookup at $binding" >&2; exit 1; }
    done
    grep -Fq 'let names_at = usize::try_from(section.link)' "$dynsym"
    grep -Fq 'let names = image.elf.bytes(names_at).ok_or(' "$dynsym"
    grep -Fq '[b".dynsym", b".dynstr", b".gnu.hash",' "$dynsym"
    grep -Fq 'let shape = match image.elf.find(NAMES[2])' "$dynsym"
    grep -Fq 'image.elf.find(b".rela.plt").map(|i| (image.elf.sections[i].offset, image.elf.bytes(i).unwrap_or_default()))' "$tls"
    grep -Fq 'first.u64_le::<32>()' "$view"
    bash "$root/scripts/extract-relr-rela.sh" "$root"
} > decode.rs

# A single extraction links EditPlan::finish to the same encode definition
# as the encoder proofs. Keep lib.rs and all its submodules intact.
cp -R "$root/crates/bald-elf-relr/src" encoder
mv decode.rs encoder/decode.rs
printf '\nextern crate self as bald_elf_relr;\npub mod decode;\n' >> encoder/lib.rs
bash "$root/scripts/extract-aeneas-relr-auth.sh" "$root" > encoder/auth.rs

# Use the module paths of the workspace extraction. Only the identity
# of the allocated section is abstract. The theorem is also checked
# against the workspace dependencies by check-aeneas.sh.
{
    echo 'pub mod bald_layout_merge_types { pub struct OutputSectionId(pub u32); }'
    echo 'pub mod bald_aarch64_auth_relr {'
    sed -e 's/^use bald_layout_merge_types/use crate::bald_layout_merge_types/' \
        -e '/^#\[derive/d' -e '/^\/\/\/ Authenticated RELR reserves/,$d' \
        "$root/crates/bald-aarch64-auth-relr/src/lib.rs"
    echo '}'
} > auth.rs

extract() {
    local crate=$1 module=$2 source=${3:-$out} name=$1
    if [[ $crate == auth ]]; then name=bald_aarch64_pauth_got; fi
    "$fork/charon/bin/charon" rustc --preset=aeneas --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$name" --crate-type lib --edition 2024 -A dead_code -C overflow-checks="$mode" \
        "$source/$crate.rs"
    "$fork/bin/aeneas" -backend lean -sequential -no-progress-bar -abort-on-error "$crate.llbc"
    if grep -nE '^(axiom|opaque) ' "$module.lean"; then
        echo "Unexpected external declaration in $module" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
}

translate_encoder() {
    local source=$1
    shift
    mkdir BaldElfRelr
    "$fork/charon/bin/charon" rustc --preset=aeneas "$@" --dest-file "$PWD/bald_elf_relr.llbc" -- \
        --crate-name bald_elf_relr --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -A dead_code "$source/lib.rs"
    "$fork/bin/aeneas" -backend lean -split-files -sequential -no-progress-bar -abort-on-error \
        -filter-trait-methods -checks -dest BaldElfRelr bald_elf_relr.llbc
}

translate_rows() {
    translate_encoder "$1" --start-from crate::decode::Rela::from_le \
        --start-from crate::decode::EditPlan::push --start-from crate::decode::packable \
        --start-from crate::decode::Area::with_used
}

translate_maps() {
    translate_encoder "$1" --start-from crate::decode::Segment::read \
        --start-from crate::decode::Segment::encode --start-from crate::decode::Elf::offset_of \
        --start-from crate::decode::span --start-from crate::decode::Dynamic::get \
        --start-from crate::decode::Tags::read --start-from crate::decode::u16_at
}

# Compile the field lemmas against each translation, including mutants.
compile_maps() {
    translate_maps "$1"
    compile_encoder
    cp "$root/verification/aeneas/RelrReads.lean" .
    "$lean" -DwarningAsError=true -o RelrReads.olean RelrReads.lean
}

compile_encoder() {
    local module
    for module in Types Funs; do
        "$lean" -DwarningAsError=true -o "BaldElfRelr/$module.olean" "BaldElfRelr/$module.lean"
    done
}

check_axioms() {
    local name="$1" axioms=${2:-'propext, Classical.choice, Quot.sound'}
    grep -Fxq "'$name' depends on axioms: [$axioms]" audit.log || {
        echo "Missing or unexpected axiom report for $name (overflow-checks=$mode)" >&2
        exit 1
    }
}

# Keep the mutable slice iterator used by the AUTH writer separate
# from the reader's shared iterator searches. Both slices use the same
# production encoder and the same byte order and integer operations.
translate_patch() {
    cp -R "$1" sites
    echo 'pub mod auth;' >> sites/lib.rs
    translate_encoder "$PWD/sites" --start-from crate::auth
    compile_encoder
}

# Recompile the patch prerequisites against the isolated translation.
# No proof built with the clean mask should supply the mutant's store.
compile_patch() {
    local mod
    translate_patch "$1"
    for mod in RelrAuthSites RelrAuthStore RelrAuthPayload; do
        cp "$root/verification/aeneas/$mod.lean" .
        "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
}

# A mutant must compile, exhibit the specific wrong result and break a
# proof that passed on the clean translation. Never edit the working tree.
check_faults() {
    local catalog="$root/scripts/relr-aeneas-mutations.tsv" baseline=$PWD
    local id crate before after clean mutant module proof lemma lines ids source
    ids=$(awk -F '\t' 'NR > 1 { if (NF != 6 || $5 == $6) exit 1; print $1 }' "$catalog")
    if [[ $ids != $'X01\nX02\nX04\nX05\nX10\nX11\nX68\nX76\nX77\nX78\nX79\nX80\nX129\nX130\nX131\nX132\nX178\nX179\nX180\nX181\nX182\nELF1\nELF2\nELF8' ]]; then
        echo "Missing or unexpected RELR mutation in $catalog" >&2
        exit 1
    fi
    echo 'import RelrHintFaults' > Baseline.lean
    echo 'import RelrMapFaults' >> Baseline.lean
    echo 'import RelrRowFaults' >> Baseline.lean
    cat "$root/verification/aeneas/RelrFaults.lean" >> Baseline.lean
    awk -F '\t' 'NR > 1 && $1 != "X11" { print "#guard " $1 " == " $5 }' "$catalog" >> Baseline.lean
    "$lean" -DwarningAsError=true Baseline.lean
    # Check the isolated row translation too. A missing definition or
    # different generated name in this slice must fail on the clean Rust.
    (
        mkdir rows
        cd rows
        export LEAN_PATH="$PWD:$baseline:$out:$libs"
        translate_rows "$out/encoder"
        compile_encoder
        "$lean" -DwarningAsError=true "$baseline/RelrRowPrimitives.lean"
        cp "$baseline/RelrRowFaults.lean" Rows.lean
        awk -F '\t' '$1 == "X79" || ($1 >= "X129" && $1 <= "X132") { print "#guard " $1 " == " $5 }' \
            "$catalog" >> Rows.lean
        "$lean" -DwarningAsError=true Rows.lean
    )
    (
        mkdir maps
        cd maps
        export LEAN_PATH="$PWD:$baseline:$out:$libs"
        compile_maps "$out/encoder"
        "$lean" -DwarningAsError=true "$baseline/RelrFields.lean"
        "$lean" -DwarningAsError=true "$baseline/RelrLookup.lean"
        cp "$baseline/RelrMapFaults.lean" Maps.lean
        awk -F '\t' '$1 >= "X178" && $1 <= "X182" { print "#guard " $1 " == " $5 }' \
            "$catalog" >> Maps.lean
        "$lean" -DwarningAsError=true Maps.lean
    )
    fault_lane() {
        lane_rows "$catalog" "$1" | while IFS=$'\t' read -r id crate before after clean mutant; do
            case "$crate" in
                layout) module=Layout; proof=RelrLayout; lemma=settlePayload ;;
                relr_writer) module=RelrWriter; proof=RelrWrite; lemma=emitBytes ;;
                flip) module=Flip; proof=RelrEndian; lemma=flipWord ;;
                auth) module=Auth; proof=DynAuthHints; lemma=next ;;
                encoder/decode.rs)
                    proof=RelrRowPrimitives
                    case "$id" in
                        X77) proof=RelrBits; lemma=next ;;
                        X129) lemma=nativeRow ;;
                        X79|X130) lemma=packed ;;
                        X131) lemma=eligible ;;
                        X132) lemma=capacity ;;
                        X178|X180) proof=RelrLookup; lemma=offsetOfAt ;;
                        X179) proof=RelrFields; lemma=segmentRead ;;
                        X181) proof=RelrLookup; lemma=spanSpec ;;
                        X182) proof=RelrLookup; lemma=dynamicGet ;;
                        *) echo "Unknown decoder mutation $id" >&2; exit 1 ;;
                    esac ;;
                encoder/auth.rs) proof=RelrAuthPatch; lemma=dataPatch ;;
                encoder/sites.rs) proof=RelrWindow; lemma=sort ;;
                encoder/window.rs) proof=RelrWindow; lemma=bitmap ;;
                encoder/lib.rs) proof=RelrAuthWindow; lemma=accept ;;
                *) echo "Unknown mutation target $crate" >&2; exit 1 ;;
            esac
            echo "Checking $id (overflow-checks=$mode)"
            mkdir "$baseline/$id"
            cd "$baseline/$id"
            export LEAN_PATH="$PWD:$baseline:$out:$libs"
            if [[ $crate == encoder/* ]]; then
                cp -R "$out/encoder" encoder
                source="$PWD/$crate"
            else
                cp "$out/$crate.rs" .
                source="$PWD/$crate.rs"
            fi
            python3 - "$source" "$before" "$after" <<'PYTHON'
from pathlib import Path
import sys
source, before, after = sys.argv[1:]
text = Path(source).read_text()
if text.count(before) != 1 or before == after:
    sys.exit(f"Stale or ambiguous edit in {source}: {before}")
Path(source).write_text(text.replace(before, after))
PYTHON
            if [[ $proof == RelrAuthPatch ]]; then
                export LEAN_PATH="$PWD:$out:$libs"
                compile_patch "$PWD/encoder"
            elif [[ $crate == encoder/* ]]; then
                if [[ $proof == RelrRowPrimitives ]]; then
                    translate_rows "$PWD/encoder"
                    compile_encoder
                elif [[ $proof == RelrLookup || $proof == RelrFields ]]; then
                    compile_maps "$PWD/encoder"
                else
                    translate_encoder "$PWD/encoder" --start-from crate::encode --start-from crate::encode_auth \
                        --start-from crate::decode::decode
                    compile_encoder
                fi
                if [[ $proof == RelrAuthWindow ]]; then
                    cp "$baseline/RelrEncoderCommon.lean" .
                    "$lean" -DwarningAsError=true -o RelrEncoderCommon.olean RelrEncoderCommon.lean
                fi
            else
                extract "$crate" "$module" "$PWD"
            fi
            if [[ $proof == RelrAuthPatch ]]; then
                cp "$root/verification/aeneas/RelrAuthFaults.lean" Counterexample.lean
            elif [[ $proof == DynAuthHints ]]; then
                cp "$root/verification/aeneas/RelrHintFaults.lean" Counterexample.lean
            elif [[ $proof == RelrRowPrimitives ]]; then
                cp "$root/verification/aeneas/RelrRowFaults.lean" Counterexample.lean
            elif [[ $proof == RelrLookup || $proof == RelrFields ]]; then
                cp "$root/verification/aeneas/RelrMapFaults.lean" Counterexample.lean
            else
                cp "$root/verification/aeneas/RelrFaults.lean" Counterexample.lean
            fi
            echo "#guard $id == $mutant && $id != $clean" >> Counterexample.lean
            "$lean" -DwarningAsError=true Counterexample.lean
            # Only an unsolved goal in the targeted theorem counts. Locate it
            # by declaration so harmless shifts in source lines are irrelevant.
            local proof_dir=$baseline
            if [[ $proof == RelrAuthPatch ]]; then proof_dir=$baseline/patch; fi
            lines=$(sed -nE "/^(private )?theorem $lemma /,/^$/=" "$proof_dir/$proof.lean" | paste -sd '|' -)
            if "$lean" -DwarningAsError=true "$proof_dir/$proof.lean" > rejection.log 2>&1 ||
               ! grep -Eq "/$proof\.lean:($lines):[0-9]+: error: unsolved goals" rejection.log; then
                cat rejection.log >&2
                echo "Expected $id to leave an unproved goal in $proof.$lemma" >&2
                exit 1
            fi
        done
    }
    run_fault_lanes fault_lane
}

check_mode() {
    local mode=$1
    echo "Checking RELR with overflow-checks=$mode"
    mkdir "$out/$mode"
    cd "$out/$mode"
    export LEAN_PATH="$PWD:$out:$libs"
    # Extract the independent helpers alongside the encoder and editor.
    (
        extract layout Layout
        extract relr_writer RelrWriter
        extract flip Flip
        extract auth Auth
    ) &
    aux_pid=$!
    translate_encoder "$out/encoder"

    # The crate also has unrelated formatting and hashing declarations.
    # Check below that none of these externals enter the proofs.
    for mod in TypesExternal Types FunsExternal Funs; do
        if [[ $mod == *External ]]; then
            template="BaldElfRelr/${mod}_Template.lean"
            [[ -f $template ]] || continue
            if [[ $mod == FunsExternal ]]; then
                # Keep only the unrelated hash declaration and the local
                # contracts for ordering. The fork provides the vector and iterator models.
                sed -n '1,/^open bald_elf_relr$/p; /^axiom Isize.Insts.CoreHashHash.hash/,+1p' "$template" > "BaldElfRelr/$mod.lean"
                cat "$root/verification/aeneas/RelrOrderingStd.lean" >> "BaldElfRelr/$mod.lean"
            else
                # Only the unrelated MaybeUninit placeholder remains opaque.
                sed -n '1,/^set_option maxRecDepth /p; /^axiom core.mem.maybe_uninit.MaybeUninit /p' \
                    "$template" > "BaldElfRelr/$mod.lean"
            fi
        fi
        "$lean" -DwarningAsError=true -o "BaldElfRelr/$mod.olean" "BaldElfRelr/$mod.lean"
    done
    wait "$aux_pid"
    (
        mkdir patch
        cd patch
        export LEAN_PATH="$PWD:$out:$libs"
        translate_patch "$out/encoder"
        local -a site_mods=(
            RelrEncoderCommon RelrAuthWindow RelrAuth
            RelrAuthFaults RelrAuthSites RelrAuthGather RelrAuthBalance RelrAuthPlan
            RelrAuthStore RelrAuthPayload RelrAuthPatch RelrAuthSlots RelrAuthTable RelrAuthImage RelrAuthJoined
        )
        for mod in "${site_mods[@]}"; do
            cp "$root/verification/aeneas/$mod.lean" .
        done
        python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
            --flag=-DwarningAsError=true "${site_mods[@]}"
        echo 'import RelrAuthFaults' > Patch.lean
        awk -F '\t' '$1 == "X11" { print "#guard X11 == " $5 }' \
            "$root/scripts/relr-aeneas-mutations.tsv" >> Patch.lean
        "$lean" -DwarningAsError=true Patch.lean
    )
    local -a relr_mods=(
        DynAuthHints RelrAuthRetry RelrHintFaults
        RelrWindow RelrEncoderCommon RelrEncode RelrAuthWindow RelrAuth RelrLoader RelrShape
        RelrLayout RelrSettlement RelrWrite RelrOctets RelrFile RelrPublish RelrPairs RelrLoad
        RelrBits RelrCursor RelrWords RelrTable RelrDecode RelrReopen RelrEndian RelrRanks
        RelrLookup RelrImage RelrCollect RelrRelatives
        RelrMapFaults RelrLoadMap RelrDestinations RelrSegment RelrLoadPair
        RelrInput RelrReads RelrFields RelrHeaders RelrProgramBounds RelrDynamic RelrColdRead RelrReaderBytes RelrReaderTags RelrRestart RelrCheckpoint
        RelrRowPrimitives RelrRowFaults RelrEditBytes RelrEditPublish RelrEditFinish RelrEditRoute RelrEditLoop RelrEdit RelrEditRestart
        RelrEditAbsent RelrEditOffset RelrRewrite RelrSave RelrReplay RelrBounds RelrIdentity
        RelrOrder RelrWire RelrRelaEncode RelrRelaTags RelrResidual RelrMapped RelrSections
        RelrSparseBounds RelrSparseIter RelrSparseLoops RelrSparseFill
        RelrSparseWrite RelrSparseResult RelrChanges RelrCaller RelrSlot RelrRefills RelrIndex RelrSelection
        RelrGnuHash RelrNames RelrCandidates RelrHashTable RelrHashWalk RelrStored
        RelrSymbol RelrDynsym RelrHashCache
        RelrDirectory RelrSectionLookup RelrRetell RelrResolve
        RelrRelaRead RelrRelaDestination RelrRelaWhole RelrSparseCollect RelrSparseRoute
        RelrRelaStep RelrRelaOpen RelrMixed RelrRelaTests
        RelrRowBytes RelrRowEffect RelrRowOrder RelrPatchCapacity
        RelrRowPlan RelrRowStore RelrRowPublish RelrRowHistory
        RelrFullAttempt RelrPatchProjection RelrPatchAttempt RelrStreamHistory
    )
    for mod in "${relr_mods[@]}"; do
        cp "$root/verification/aeneas/$mod.lean" .
    done
    # Two check_mode processes run concurrently; two workers each use a four-core runner.
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "${relr_mods[@]}"
    cat patch/audit.log >> audit.log
    check_axioms Relr.Dynamic.Backend.Auth.Extracted.next
    check_axioms Relr.Dynamic.Backend.Auth.Extracted.reserve
    for name in reservationRebound pending sort bitmap fillPairs fill encodeSites rejectOdd elf64Pair elf64Windows \
        AuthSites.dataPacks AuthSites.gotPacks AuthSites.residual AuthSites.gather AuthSites.evaluated \
        AuthSites.partitionSize AuthSites.settle AuthSites.shrink AuthSites.retained AuthSites.agreement \
        AuthSites.relayout AuthSites.shrinkForcesRela AuthSites.readWire AuthSites.borrow AuthSites.wordStore \
        AuthSites.preserved AuthSites.dataPatch AuthSites.gotPatch AuthSites.filled AuthSites.tableSlots \
        AuthSites.table AuthSites.reservedImage AuthSites.gotImage AuthSites.publishImage AuthSites.joined \
        Auth.accept Auth.fill Auth.advance Auth.encodeSites ordinaryLoader authLoader settleTable \
        settleAbsent settleReservation borrowedTable maximumTable emptyAfterRetry retryBitmap pairSection \
        writeStep writeAll admission skipped writeFile onePass publication readPublished settledLoader \
        flipWord swapTable stream exchange sortRanks Reader.visitWord \
        decodeTotal decodeExact decodeSpec decodeBudget decodePeakAttained decodePublished \
        tableLookup relativeRecords restartTable restartRecords checkpointTable rewriteTable restartEdit rewriteFile replayEdits \
        mappedBounds arrayBounds elfIdentity orderedRows encodeRow residualWrites mappedStore sectionBounds \
        sparseAdmission sparseTransfers sparseStageInto sparseStage sparseWrites sparseResult Changes.symbolEq Changes.payloadEq \
        Changes.checkpoint Changes.bypass Changes.keepSymbolEq Changes.rowTestEq \
        Changes.Refills.chooseEq Changes.Refills.releaseEq Changes.Refills.buildEq \
        Changes.Selection.orderEq Changes.Selection.classifyEq Changes.Selection.collectEq Changes.Selection.buildEq \
        Changes.Names.hashEq Changes.Names.readEq Changes.Candidates.inspectEq Changes.Candidates.appendEq \
        Changes.Candidates.buildEq Changes.Gnu.shapeEq Changes.Gnu.walkEq Changes.Gnu.lookupEq \
        Changes.Gnu.recoverEq Changes.Gnu.recoverOriginal Changes.Gnu.storedEq Changes.Gnu.cacheEq Changes.Gnu.ready \
        Changes.Dynsym.readEq Changes.Dynsym.atEq Changes.Dynsym.tableEq Changes.Dynsym.indexEq \
        Changes.Dynsym.filterEq Changes.Dynsym.missingIndex \
        Changes.localEditEq Changes.putLazy Changes.slotEq Changes.retellEq Changes.Indices.buildEq Changes.rebuildEq \
        Directory.rowEq Directory.readEq Directory.findNamedEq Directory.pltEq \
        Directory.gatherEq Directory.locateEq Directory.complete \
        Reader.offsetOfAt Reader.dynamicGet Reader.spanSpec Reader.segmentRead Reader.firstMapping \
        Reader.contiguous Reader.excludesBss Reader.separateMappings Reader.fileExtent \
        Reader.firstEntry Reader.reopenedTag Reader.encodeSegment Reader.headerRoundTrip Reader.emittedPair \
        Reader.shortSegment Reader.programBounds Reader.scanRows Reader.directoryExact Reader.reopenExact \
        Changes.checkExportsEq Changes.readRequestEq Changes.resolveEq Residual.serializeEq \
        Mixed.lookupEq Mixed.tagRoom Mixed.setTag Mixed.setMissing Mixed.sparseTags Mixed.fullTable Mixed.wholeTags \
        Mixed.readBack Edit.readAndStage Edit.stagedBytes Edit.commonSuffix Edit.samePlan Edit.exchanged Edit.exposed \
        Edit.nativeRow Edit.packed Edit.eligible \
        Edit.planned Edit.visits Edit.savedAddend Edit.savedTable Edit.publicationResult Edit.lastEdit \
        Edit.refusedHistory Edit.exchangeHistory passHint Attempts.fullAttempt \
        Attempts.grantEq Attempts.stagedValue Attempts.patchProjection Attempts.patchAttempt \
        Attempts.step Attempts.runExact Attempts.history \
        Mixed.readAt Mixed.readEncoded Mixed.roundTrip Mixed.readChunks Mixed.relaDynEq Mixed.fallbackEq \
        Mixed.pltRows Mixed.pltRoom Mixed.readLazyEq Mixed.wholeEq \
        InPlace.holesEq InPlace.incomingEq InPlace.othersEq Mixed.stageSliceEq Mixed.trySparseEq Mixed.routeEq \
        Mixed.rows Mixed.editEq Mixed.checkHeaderEq Mixed.supportedEq Mixed.checkImageEq \
        Mixed.inspectEq Mixed.stepEq Mixed.replay; do
        check_axioms "Relr.Extracted.$name"
    done
    check_axioms Relr.Extracted.Edit.capacity "propext, Quot.sound"
    for name in Relr.Extracted.Reader.coldRead Relr.Extracted.Reader.reopen; do
        check_axioms "$name"
    done
    for name in decode table relatives Table.rewrite rewrite; do
        check_axioms "bald_elf_relr.decode.$name"
    done
    check_faults
}

# The modes share only read-only inputs. Wait for both before removing the
# temporary directory, and propagate a failure from either proof.
check_mode no &
unchecked=$!
check_mode yes &
checked=$!
status=0
wait "$unchecked" || status=$?
wait "$checked" || status=$?
exit "$status"

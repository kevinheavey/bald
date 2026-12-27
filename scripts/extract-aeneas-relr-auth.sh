#!/usr/bin/env bash
# Emit the AUTH planner and writer alongside the unchanged RELR encoder.
# Only the two fixture callbacks below supply inputs. The data visits
# are duplicates and the backed GOT has already been mapped by the caller.
set -euo pipefail
root=$1
rust="$root/crates"
abi="$rust/bald-elf-abi/src/lib.rs"
data="$rust/bald-pauth-data/src/lib.rs"
pauth="$rust/bald-pauth-relr/src/lib.rs"
addr="$rust/bald-address-domains/src/lib.rs"

cat <<'RS'
// The linker's layout, identifiers and diagnostics are outside this slice.
pub type OutputSectionId = u32;
pub type GlobalId = u32;
pub type InputSymbolId = u32;
pub struct Error;
pub type Result<T> = std::result::Result<T, Error>;
impl From<std::num::TryFromIntError> for Error {
    fn from(_: std::num::TryFromIntError) -> Self { Self }
}
impl From<std::array::TryFromSliceError> for Error {
    fn from(_: std::array::TryFromSliceError) -> Self { Self }
}
mod bald_error {
    pub mod implementation {
        pub fn missing(_: &'static str) -> super::super::Error { super::super::Error }
        pub fn literal(_: &'static str) -> super::super::Error { super::super::Error }
    }
}
pub struct DynsymMap;
pub struct Symbol(u32);
impl Symbol { fn get(self) -> u32 { self.0 } }
impl DynsymMap { fn get(&self, _: GlobalId) -> Option<Symbol> { None } }
RS
sed -e '1d' -e '/^#\[derive/d' -e '/^#\[cfg(test)\]/,$d' "$rust/bald-aarch64-auth-relr/src/lib.rs"
echo 'pub fn reserve(hints: Hints) -> State { State::reserve(hints, |_| 0) }'
echo '#[derive(Clone, Copy)]'
echo '#[repr(C, packed)]'
sed -n '/^pub struct Rela {$/,/^}$/p; /^impl Rela {$/,/^}$/p' "$abi"
# Extract the constants from define_relocations! without its diagnostic lookup.
sed -n -E 's/^ +pub (R_AARCH64_AUTH_(RELATIVE|ABS64|IRELATIVE)) = ([0-9]+),$/pub const \1: u32 = \3;/p' "$rust/bald-aarch64-pauth/src/lib.rs"
echo '#[derive(Clone, Copy, PartialEq)]'
sed -n '/^pub enum Kind {$/,/^}$/p' "$data"
echo '#[derive(Clone, Copy)]'
sed -n '/^pub struct Record {$/,/^}$/p; /^impl Record {$/,/^}$/p' "$data"
echo 'mod bald_aarch64_pauth_got { use super::*;'
echo 'mod bald_aarch64_auth_relr { pub use super::super::packable; }'
sed -n '/^pub fn packed(/,/^}$/p' "$rust/bald-aarch64-pauth-got/src/lib.rs" | sed 's/bald_elf_abi::Rela/Rela/'
echo '}'
# Preserve the production checked arithmetic and conversion on a transparent offset.
echo '#[derive(Clone, Copy)] pub struct FileOffset(pub u64);'
echo 'impl FileOffset {'
sed -n '/^            pub const fn checked_add(self, length: u64)/,/^            }$/p' "$addr"
echo '}'
sed -n '/^impl TryFrom<FileOffset> for usize {/,/^}/p' "$addr" | sed 's/-> Result</-> std::result::Result</'
sed -n '/^fn remaining_rela(/,/^}$/p; /^pub struct Plan {$/,/^}$/p' "$pauth"
echo '#[derive(Clone, Copy)]'
sed -n '/^enum Site {$/,/^}$/p; /^impl Site {$/,/^}$/p; /^struct Addresses(/,/^fn collect(/p; /^fn collect(/,/^}$/ { /^fn collect(/!p; }' "$pauth"
sed -n '/^fn write_word(/,/^}$/p; /^fn write_table(/,/^}$/p; /^fn patch(/,/^}$/p' "$pauth"
cat <<'RS'
fn evaluate(fallback: bool, data: Site, got: Site) -> Result<Plan> {
    collect(fallback, |addresses| {
        addresses.push(data)?;
        addresses.push(data)?;
        addresses.push(got)
    })
}
fn apply(output: &mut [u8], site: Site, pos: u64, big: bool) -> Result<bool> {
    patch(output, site, |_| Ok(pos), big)
}
RS

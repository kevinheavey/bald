#!/usr/bin/env bash
# Supply the observable metadata fields and specialize the generic store
# to the production instantiation. Keep the array, iterator and loop intact.
set -euo pipefail
root=$1
endian="$root/crates/bald-binary-read/src/endian.rs"
grep -Fxq 'pub type Le = Order<false>;' "$endian"
grep -Fq 'Endian::Little => self.to_le_bytes(),' "$endian"
grep -Fq 'const SIZE: usize = size_of::<$ty>();' "$endian"
cat <<'RS'
pub mod bald_input_name {
    #[derive(Clone, Copy)]
RS
sed -n '/^pub struct MetadataIdentity {$/,/^}$/p' "$root/crates/bald-input-name/src/lib.rs"
cat <<'RS'
    #[derive(Clone, Copy)]
    pub struct Metadata { pub id: MetadataIdentity, pub ctime_ns: u64, pub regular: bool }
    impl Metadata { pub fn is_file(&self) -> bool { self.regular } }
    pub fn metadata_identity(m: &Metadata) -> &MetadataIdentity { &m.id }
    pub fn change_time_ns(m: &Metadata) -> u64 { m.ctime_ns }
}
RS
sed -n '/^    fn put_at<T: Int>(/,/^    }$/p' "$endian" |
    sed 's/fn put_at<T: Int>(/fn put_at(/;s/&mut (impl IndexMut<Range<usize>, Output = \[u8\]> + ?Sized)/\&mut [u8]/;s/ v: T)/ v: u64)/;s/T::SIZE/8/g;s/v.to_bytes(Self::ENDIAN).as_ref()/\&v.to_le_bytes()/g'
sed -n '/^fn metadata_stamp(/,/^}$/p' "$root/crates/bald-output-retain/src/lib.rs" |
    sed 's/std::fs::Metadata/bald_input_name::Metadata/;s/Le::put_at::<u64>/put_at/'
cat <<'RS'
pub struct Path<'a> { pub stat: Result<bald_input_name::Metadata, ()>, pub saved: Result<&'a [u8], ()> }
fn metadata(p: &Path) -> Result<bald_input_name::Metadata, ()> { p.stat }
fn stamp_path<'a>(p: &Path<'a>) -> Result<&'a [u8], ()> { p.saved }
mod bald_input_cache_io {
    pub fn read_regular<'a>(p: &Result<&'a [u8], ()>) -> Result<&'a [u8], ()> { *p }
}
RS
sed -n '/^fn stamp(/,/^}$/p; /^fn intact(/,/^}$/p; /^fn sealed(/,/^}$/p' "$root/crates/bald-output-retain/src/lib.rs" |
    sed 's/std::fs::metadata(/metadata(/g;s/std::fs::Metadata/bald_input_name::Metadata/g'

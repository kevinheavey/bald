An object cache cannot accept a raw location, including the direct input sentinel.

```compile_fail,E0308
use bald_pe_extract_types::{ExtractionCache, ParsedCoff};
fn insert<'a>(cache: &mut ExtractionCache<'a>, object: ParsedCoff<'a>) {
    cache.objects.insert((0, u64::MAX), object);
}
```

Direct inputs cannot be retained as archive members.

```compile_fail,E0308
use bald_pe_extract_types::{ExtractionCache, ParsedCoff, direct_object_key};
fn replay<'a>(cache: &mut ExtractionCache<'a>, object: ParsedCoff<'a>) {
    cache.retained_native_members.push((direct_object_key(0), object));
}
```

A provider list must stay in the order of its directory.

```compile_fail,E0616
use bald_pe_extract_types::ProviderCandidates;
let mut rows = ProviderCandidates::from_entries(&[(0, (4, 10)), (1, (5, 12))], 2, Default::default());
rows.members.swap(0, 1);
```

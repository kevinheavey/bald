The plan cannot replace offsets or bytes with a different table.

```compile_fail,E0616
use bald_output_section_headers::SectionHeaderPlan;
fn replace<'a>(a: &mut SectionHeaderPlan<'a>, b: SectionHeaderPlan<'a>) {
    a.name_offsets = b.name_offsets;
}
```

```compile_fail,E0616
use bald_output_section_headers::SectionHeaderPlan;
fn replace<'a>(a: &mut SectionHeaderPlan<'a>, b: SectionHeaderPlan<'a>) {
    a.shstrtab = b.shstrtab;
}
```

Neither column can be changed on the owning table.

```compile_fail,E0616
use bald_output_section_headers::SectionNames;
fn replace(a: &mut SectionNames, b: SectionNames) {
    a.offsets = b.offsets;
}
```

```compile_fail,E0616
use bald_output_section_headers::SectionNames;
fn replace(a: &mut SectionNames, b: SectionNames) {
    a.bytes = b.bytes;
}
```

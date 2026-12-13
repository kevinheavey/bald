A veneer belongs to an output section, even when its branch originates in an input.

```compile_fail,E0308
fn place(veneer: bald_layout_records::Veneer, input: bald_input_types::InputSectionId) {
    let _ = veneer.in_section(input);
}
```

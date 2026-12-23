use bald_layout_script_empty::names::SectionNames;
use bald_layout_section_init::empty_section;

#[test]
fn names_find_what_a_scan_does() {
    for count in [0, 1, 100, 127, 128, 500] {
        // Repeated names, in no order.
        let name = |i: usize| format!(".s{}", i * 7919 % 150);
        let sections: Vec<_> = (0..count).map(|i| empty_section(name(i).as_bytes(), 0, 1)).collect();
        let names = SectionNames::default();
        for name in (0..160).map(|i| format!(".s{i}")).chain(["".into(), ".s".into(), "z".into()]) {
            for step in [1, 2, 3, 1000] {
                let accept = |index: usize| index % step == step - 1;
                let named = |&index: &usize| *sections[index].name == *name.as_bytes() && accept(index);
                assert_eq!(names.find(&sections, name.as_bytes(), accept), (0..count).find(named), "{name} {step}");
            }
        }
    }
}

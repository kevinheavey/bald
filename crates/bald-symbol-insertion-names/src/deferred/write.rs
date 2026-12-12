{
    assert_eq!(names.len(), slot.len(), "an input's LLD insertion names changed while written");
    for (row, name) in slot.iter_mut().zip(names) {
        row.write(name);
    }
}

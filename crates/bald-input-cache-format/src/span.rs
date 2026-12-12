|offset: usize, len: usize, align: usize| -> Option<&'link [u8]> {
    if !offset.is_multiple_of(align) {
        return None;
    }
    data.get(offset..offset.checked_add(len)?)
}

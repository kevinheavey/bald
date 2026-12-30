pub struct Group<'a> {
    pub name: &'a [u8],
    pub entries: Vec<(u8, usize)>,
}

/// A borrow of one of two vectors, picked in the inner of two loops, which can `continue` instead.
pub fn twice(groups: &[Group<'_>], n: usize) -> Result<(), ()> {
    let mut a = vec![false; n];
    let mut b = vec![false; n];
    for group in groups {
        for &(kind, index) in &group.entries {
            let seen = match kind {
                0 => &mut a[index],
                _ => &mut b[index],
            };
            if *seen {
                return Err(());
            }
            *seen = true;
        }
    }
    Ok(())
}

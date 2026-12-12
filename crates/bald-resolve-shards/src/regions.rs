{
    let mut rest = &mut globals.spare_capacity_mut()[..total];
    for (keyed_count, unkeyed_count, _) in &numbered {
        let (region, tail) = std::mem::take(&mut rest).split_at_mut((keyed_count + unkeyed_count) as usize);
        regions.push(region);
        rest = tail;
    }
}

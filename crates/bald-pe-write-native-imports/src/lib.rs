//! A PE link's native import tables, found again after script layout.
use bald_coff::CoffObject;

/// Script layout can move native tables after their provisional discovery.
pub fn refresh(objects: &[CoffObject<'_>], prepared: &mut bald_pe_write_prepare::Prepared<'_>) {
    if prepared.idata_section.is_some() {
        return; // Mixed tables retain the synthetic planner's shared spans.
    }
    let Some(import) = prepared.traditional_import.as_mut() else { return };
    let mut descriptors = None;
    let mut iat = None;
    for (oi, object) in objects.iter().enumerate() {
        for (si, section) in object.sections.iter().enumerate() {
            let placement = prepared.placements[oi][si];
            if placement.dropped() || placement.out != import.out || section.size_of_raw_data == 0 {
                continue;
            }
            let bounds = match object.section_name_at(si) {
                b".idata$2" => &mut descriptors,
                b".idata$5" => &mut iat,
                _ => continue,
            };
            let end = placement.off + u64::from(section.size_of_raw_data);
            let span = bounds.get_or_insert((placement.off, end));
            span.0 = span.0.min(placement.off);
            span.1 = span.1.max(end);
        }
    }
    if let Some((start, end)) = descriptors {
        import.dir_off = start;
        import.dir_size = end + 20 - start;
    }
    if let Some((start, end)) = iat {
        import.iat_off = start;
        import.iat_size = end - start;
    }
}

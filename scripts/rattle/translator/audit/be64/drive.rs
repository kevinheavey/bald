fn big_endian(c: &Case, par: &Par) -> Reply {
    use bald_error_core::{ErrorKind, marker_kind};
    let data = c.wire;
    // The ppc64 .opd rewrite can grow an object or its summary. It
    // belongs to a separate input consumer, outside these projections.
    if data.len() >= 20 {
        assert!(!(data[16..18] == [0, 1] && data[18..20] == [0, 21]));
    }
    if c.op == 24 {
        let mut image = data.to_vec();
        let mut used = 0;
        if let Some(job) = BigEndianJob::new(par, &image) {
            assert_eq!(job.room(), 0);
            used = job.apply_for(par, &mut image, data.len(), true, false);
        }
        return ok(image, used as u64, 0);
    }
    let image = match be64_object(par, data, c.op == 23) {
        Ok(image) => image,
        Err(e) => {
            let code = match e.chain().find_map(marker_kind) {
                None => 7,
                Some(ErrorKind::UnsupportedFeature) => 8,
                _ => panic!("unknown BE64 error category"),
            };
            return image_problem(code, e.to_string());
        }
    };
    if c.op != 22 {
        return ok(image, 0, 0);
    }
    // Read section metadata from the resulting image without assuming
    // that the section header table is at the end of the object.
    let offset = Le::get64(&image[40..48]) as usize;
    let mut count = Le::get16(&image[60..62]) as usize;
    let mut index = Le::get16(&image[62..64]) as usize;
    let remaining = &image[offset..];
    if count == 0 {
        count = Le::get64(&remaining[32..40]) as usize;
    }
    if index == 0xffff {
        index = Le::get32(&remaining[40..44]) as usize;
    }
    assert!(index < count);
    let table = &remaining[..count * 64];
    let header = &table[index * 64..][..64];
    let start = Le::get64(&header[24..32]) as usize;
    let length = Le::get64(&header[32..40]) as usize;
    let mut request = table.to_vec();
    request.extend_from_slice(&image[start..start + length]);
    request.extend_from_slice(&image);
    let input = Case {
        op: 17,
        flags: c.flags | 16,
        codec: 0,
        size: image.len() as u64,
        align: 0,
        offset: length as u64,
        span: count as u64,
        wire: &request,
    };
    parse_object(par, &input)
}

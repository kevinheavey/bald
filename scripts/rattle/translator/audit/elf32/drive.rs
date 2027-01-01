fn image_problem(code: u8, message: String) -> Reply {
    Reply { code, first: 0, second: 0, message, bytes: Vec::new() }
}

fn elf_image(c: &Case, par: &bald_par::Par) -> Reply {
    let file = c.wire;
    assert_eq!(file.get(4), Some(&1));
    let summary = c.op == 20;
    let relocatable = c.flags & 64 != 0;
    // A non-summary ET_REL at 256 KiB or more may need the Linux
    // mapping owner. Such inputs are outside this focused client.
    if file.len() >= 256 << 10 && !summary {
        let ty = Le::get16(&file[16..18]);
        assert!(ty != 1 && ty.swap_bytes() != 1);
    }
    let image = match widen_object(par, file, summary, relocatable) {
        Ok(data) => data,
        Err(problem) => return problem,
    };
    if c.op != 19 {
        return ok(image, 0, 0);
    }

    // Give the widened section table and the very same image to the
    // object parser. The driver only forwards complete table ranges.
    let offset = Le::get64(&image[40..48]) as usize;
    let mut count = Le::get16(&image[60..62]) as usize;
    let mut index = Le::get16(&image[62..64]) as usize;
    let table = &image[offset..];
    if count == 0 {
        count = Le::get64(&table[32..40]) as usize;
    }
    if index == 0xffff {
        index = Le::get32(&table[40..44]) as usize;
    }
    assert!(index < count && count * 64 == table.len());
    let header = &table[index * 64..][..64];
    let start = Le::get64(&header[24..32]) as usize;
    let length = Le::get64(&header[32..40]) as usize;
    let mut request = table.to_vec();
    request.extend_from_slice(&image[start..start + length]);
    request.extend_from_slice(&image);
    let input = Case {
        op: 17,
        flags: c.flags | 2 | 16,
        codec: 0,
        size: image.len() as u64,
        align: 0,
        offset: length as u64,
        span: count as u64,
        wire: &request,
    };
    parse_object(par, &input)
}

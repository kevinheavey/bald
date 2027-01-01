// Compare the public transition from section metadata to a set of eager
// and deferred overrides. First-use reads race on cloned views. Values
// and errors must agree, and successful reads must share storage.
fn inspect_overrides(par: &bald_par::Par, map: &sections::Overrides, count: usize) -> Reply {
    let clone = map.clone();
    let before = map.deferred_sections();
    assert_eq!(before, clone.deferred_sections());
    let mut records = Vec::new();
    let mut present = 0;
    for index in 0..count as u32 {
        let Some((size, alignment)) = map.geometry(index) else {
            assert!(!map.contains_key(&index));
            assert!(clone.bytes(index).is_none());
            records.push(0);
            continue;
        };
        present += 1;
        assert!(map.contains_key(&index));
        assert_eq!(clone.geometry(index), Some((size, alignment)));
        let pending = before.contains(&index);
        let views = [map, &clone];
        let pair = paired(par, |i| views[i].bytes(index).unwrap().map_err(|e| e.to_string()));
        match (&pair[0], &pair[1]) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a.len() as u64, size);
                assert_eq!(a, b);
                assert_eq!(a.as_ptr(), b.as_ptr());
                records.push(if pending { 2 } else { 1 });
                records.extend_from_slice(&size.to_le_bytes());
                records.extend_from_slice(&alignment.to_le_bytes());
                records.extend_from_slice(a);
            }
            (Err(a), Err(b)) => {
                assert!(pending);
                assert_eq!(a, b);
                records.push(3);
                records.extend_from_slice(&size.to_le_bytes());
                records.extend_from_slice(&alignment.to_le_bytes());
                records.extend_from_slice(&(a.len() as u64).to_le_bytes());
                records.extend_from_slice(a.as_bytes());
            }
            _ => panic!("inconsistent cached result"),
        }
        assert_eq!(map.bytes(index).unwrap().map_err(|e| e.to_string()), pair[0]);
    }
    let after = map.deferred_sections();
    assert_eq!(after, clone.deferred_sections());
    for pending in [before, after] {
        records.extend_from_slice(&(pending.len() as u32).to_le_bytes());
        for index in pending {
            records.extend_from_slice(&index.to_le_bytes());
        }
    }
    ok(records, count as u64, present)
}

fn parse_object(par: &bald_par::Par, c: &Case) -> Reply {
    let (header_data, rest) = c.wire.split_at(c.span as usize * 64);
    let (names, bytes) = rest.split_at(c.offset as usize);
    let mut headers = Vec::new();
    for h in header_data.as_chunks::<64>().0 {
        headers.push(Shdr {
            sh_name: Le::get32(&h[..4]),
            sh_type: Le::get32(&h[4..8]),
            sh_flags: Le::get64(&h[8..16]),
            sh_addr: Le::get64(&h[16..24]),
            sh_offset: Le::get64(&h[24..32]),
            sh_size: Le::get64(&h[32..40]),
            sh_link: Le::get32(&h[40..44]),
            sh_info: Le::get32(&h[44..48]),
            sh_addralign: Le::get64(&h[48..56]),
            sh_entsize: Le::get64(&h[56..]),
        });
    }
    // Allow a sparse tail of zeroes in the input to cross the real 128 MiB
    // overlap threshold without shipping that many bytes in every request.
    let mut data = bytes.to_vec();
    assert!(bytes.len() as u64 <= c.size && c.size <= 256 << 20);
    data.resize(c.size as usize, 0);
    let storage = policy(c.flags & 4 != 0, c.flags & 8 != 0);
    let inputs = sections::Inputs {
        data: &data,
        headers: &headers,
        names,
        elf32: c.flags & 2 != 0,
        lld: c.flags & 1 != 0,
        has_rewrites: c.flags & 16 != 0,
    };
    with_object(par, &data, |par| {
        match sections::parse_for_link(par, &storage, "member.o", inputs, c.flags & 32 != 0) {
            Ok(None) => ok(Vec::new(), 0, 0),
            Ok(Some(map)) => inspect_overrides(par, &map, headers.len()),
            Err(error) => {
                let causes = section_causes(error);
                let message = causes.join("\n");
                Reply { code: 6, first: causes.len() as u64, second: 0, message, bytes: Vec::new() }
            }
        }
    })
}

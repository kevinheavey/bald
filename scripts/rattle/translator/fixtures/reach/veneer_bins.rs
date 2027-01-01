// Each chunk owns a disjoint subrange of every histogram bin. Account
// for skipped branches in the indices, and for empty input files.
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_par::Par;
use bald_veneer_bins::{Bins, Call, Origin};

const WIDTH: u64 = 1 << 20;

fn section(addr: u64, size: u64) -> OutputSection {
    OutputSection {
        name: Box::default(),
        flags: 0,
        sh_type: 0,
        script_command: None,
        align: 1,
        size,
        entsize: 0,
        addr,
        lma: Default::default(),
        offset: Default::default(),
        rank: 0,
        mbind_node: 0,
        inputs: Default::default(),
        script_name_primary: false,
        backend_metadata: Default::default(),
        script_input_policy: Default::default(),
    }
}

fn main() {
    let sections = [section(4 * WIDTH, 3 * WIDTH - 1), section(9 * WIDTH, 3 * WIDTH)];
    let id = OutputSectionId::from_u32;
    let mut expected = vec![Vec::new(); 7];
    let mut by_file = Vec::new();
    let mut bases = Vec::new();
    let mut base = 0usize;
    for file in 0..21 {
        bases.push(base);
        let mut calls = Vec::new();
        let count = if file % 5 == 0 { 0 } else { 17303 + file };
        for local in 0..count {
            if local % 43 == 0 {
                continue;
            }
            let output = (local + file) % 2;
            let bin = (local / 2 + file) % 3;
            let within = if local % 3 == 0 { 0 } else { WIDTH - 2 };
            let site = sections[output].addr + bin as u64 * WIDTH + within;
            let target = (base + local) as u64 * 19;
            calls.push(Call { out_sec: id(output as u32), index: local as u32, site, target, origin: Origin::UNKNOWN });
            expected[3 * output + bin].push(((base + local) as u32, site, target));
        }
        base += count;
        by_file.push(calls);
    }
    for workers in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            let bins = Bins::new(par, &by_file, &bases, &[id(1), id(0)], &sections);
            for output in 0..2 {
                let section_id = id(output as u32);
                let mut count = 0;
                for (i, bucket) in bins.from(section_id, 0).enumerate() {
                    let start = i as u64 * WIDTH;
                    let range = bins.between(section_id, start, start + WIDTH);
                    assert_eq!(bucket.as_ptr(), range.as_ptr());
                    assert_eq!(bucket.len(), range.len());
                    let reference = &expected[output * 3 + i];
                    assert_eq!(bucket.len(), reference.len());
                    for (k, item) in bucket.iter().enumerate() {
                        assert_eq!((item.index, item.site, item.target), reference[k]);
                    }
                    count += 1;
                }
                assert_eq!(count, 3 + output);
            }
        });
    }
    println!("veneer bin ranges checked");
}

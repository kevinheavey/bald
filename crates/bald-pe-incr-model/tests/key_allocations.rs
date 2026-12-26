use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::keys::section_keys;
use bald_pe_write_types::InputSectionId;
use bald_test_support_alloc::Requests;

#[global_allocator]
static ALLOCATOR: Requests<false> = Requests::new();

fn main() {
    // cargo nextest lists a binary's tests (`--list`), then runs each by name:
    // this harness is one test.
    if std::env::args().any(|arg| arg == "--list") {
        if !std::env::args().any(|arg| arg == "--ignored") {
            println!("main: test");
        }
        return;
    }
    // Standalone harness: fixture setup, checks and destruction are outside
    // counting, and no test-runner threads affect the counters.
    // Large objects' keys are built on the thread pool: started uncounted.
    #[expect(
        clippy::disallowed_methods,
        reason = "a test root: every global-pool worker started before counting; no lock is held"
    )]
    rayon::broadcast(|_| ());
    bald_test_support_par::par(|par| {
        for count in [0, 1, 16, 4096] {
            let mut data = vec![0; 20 + count * 40];
            Le::put_at::<u16>(&mut data, 0, 0x8664u16);
            Le::put_at(&mut data, 2, count as u16);
            for i in 0..count {
                data[20 + i * 40..26 + i * 40].copy_from_slice(b".rdata");
            }
            let object = CoffObject::parse("keys.obj", &data).unwrap();
            for shape in ["plain", "leaders", "star", "chain", "forward", "self", "cycle"] {
                let roles: Vec<_> = (0..count)
                    .map(|i| {
                        let leader = Some(Comdat::Leader {
                            key: bald_pe_comdat::Key::section(0),
                            selection: bald_pe_comdat::LeaderMode::ANY,
                        });
                        match shape {
                            "plain" => None,
                            "leaders" => leader,
                            "star" if i != 0 => {
                                Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(0) })
                            }
                            "chain" if i != 0 => {
                                Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(i - 1) })
                            }
                            "forward" if i + 1 < count => {
                                Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(i + 1) })
                            }
                            "self" => Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(i) }),
                            "cycle" => Some(Comdat::Associative {
                                parent: InputSectionId::from_usize_unchecked((i + 1) % count),
                            }),
                            _ => leader,
                        }
                    })
                    .collect();
                let (keys, counts) = ALLOCATOR.count(|| section_keys(par, &object, &roles));
                let (allocations, reallocations) = (counts.allocations, counts.reallocations);
                assert_eq!(keys.len(), count);
                // Each key is one allocation that grows at most a few times; only
                // COMDAT leaders and association chains need a second buffer.
                let per_key = if matches!(shape, "plain" | "self" | "cycle") { 1 } else { 2 };
                assert!(allocations <= per_key * count + 16, "{shape}-{count}: {allocations} allocations");
                assert!(reallocations <= 3 * count + 16, "{shape}-{count}: {reallocations} reallocations");
                drop(keys);
            }
        }
    });
}

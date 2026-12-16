// The harness appends this entry point to an unmodified scan-order crate
// so private ScanOrder and Visit fields need no production visibility changes.
fn main() {
    use bald_resolve_group_growing::Event;
    for f in 0u8..32 {
        for event in [
            Event::StrongReference,
            Event::WeakReference,
            Event::StrongDefinition,
            Event::WeakDefinition,
            Event::Common,
        ] {
            let mut result = f;
            let changed = event.note(&mut result);
            println!("{result} {}", u8::from(changed));
        }
    }
    let mut order = ScanOrder {
        rank: vec![1, 2, 2, 2, 2, 3],
        read_until: None,
        explicit_groups: vec![],
        start: vec![0, 1, 1, 3, 3, 5],
        lld: false,
        keeps_commons: false,
        skip_backward: true,
        skip_backward_from_dsos: false,
    };
    for lld in [false, true] {
        order.lld = lld;
        for i in 0..order.inputs() {
            for j in 0..order.inputs() {
                for counter in [0, 1, 2, u32::MAX - 1] {
                    let visit = order.read(j).with_group_pass(counter);
                    let (v, sweep) = order.next_sweep(i, (visit, counter), j);
                    let (class, index) = order.key(i, j);
                    println!(
                        "{class} {index} {} {} {} {sweep} {}",
                        v.rank, v.pass, v.archive, u8::from(order.blocks(i, j))
                    );
                }
            }
        }
    }
}

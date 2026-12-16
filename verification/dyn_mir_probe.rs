use bald_dynamic::SharedObject;
use bald_input_types::DsoId;
use rustc_hash::FxHashSet;

// RETAINED_DIRECT

fn show(xs: &[DsoId]) -> String {
    if xs.is_empty() {
        return "-".to_owned();
    }
    xs.iter().map(|v| v.index().to_string()).collect::<Vec<_>>().join(",")
}

fn main() {
    let bytes = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    std::panic::set_hook(Box::new(|_| {}));
    bald_par::Par::enter(|par| {
        let storage = bald_input_storage::LinkStorage::new();
        let dsos: Vec<_> = (0..65)
            .map(|_| SharedObject::parse(par, &storage, "sample".into(), "sample", &bytes, false).unwrap())
            .collect();
        for n in [0usize, 1, 2, 3, 4, 5, 8, 31, 32, 33, 64, 65] {
            for seed in 0..if n <= 5 { 1 << n } else { 8 } {
                let uses: Vec<_> =
                    (0..n).filter(|i| (seed >> (i % 8)) & 1 != 0).map(DsoId::from_usize_unchecked).collect();
                let set = uses.iter().copied().collect();
                for period in [1, 2, 3, 7, 65] {
                    let ids: Vec<_> = (0..=n).map(|i| DsoId::from_usize_unchecked(i % period)).collect();
                    for len in n.saturating_sub(1)..=n + 1 {
                        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            retained_direct(&dsos[..n], &set, &ids[..len])
                        }));
                        assert_eq!(result.is_err(), len < n);
                        let out = result.map(|xs| show(&xs)).unwrap_or_else(|_| "panic".to_owned());
                        println!("{n} {} {} {out}", show(&uses), show(&ids[..len]));
                    }
                }
            }
        }
    });
}

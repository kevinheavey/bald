use bald_eh_frame::collect;
use bald_test_support_eh_frame::Fixture;

#[test]
fn fragment_owners_follow_cie_keys_and_input_order() {
    for threads in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for (cies, fdes) in
            [(0, 0), (1, 1024), (2, 1024), (17, 1024), (32, 1024), (33, 1024), (1024, 16384), (4096, 65536)]
        {
            for shape in bald_test_support_eh_frame::Shape::ALL {
                let fixture = Fixture::new(cies, fdes, shape);
                bald_test_support_par::install(&pool, |par| {
                    fixture.with_inputs(par, |diagnostics, files, resolution, placements| {
                        fixture.check(&collect(par, diagnostics, files, resolution, placements).unwrap());
                    })
                });
            }
        }
    }
}

use bald_macho_write::next_gathered;
use bald_par::Par;

/// A link hung when no other worker woke for the gathering job.
#[test]
fn waiting_for_a_gathering_job_nobody_took_runs_it() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let (busy, started) = std::sync::mpsc::channel();
    let (finish, finished) = std::sync::mpsc::channel::<()>();
    #[expect(clippy::disallowed_methods, reason = "a test's root")]
    Par::spawn_on(&pool, move |_| {
        busy.send(()).unwrap();
        let _ = finished.recv();
    });
    started.recv().unwrap();
    #[expect(clippy::disallowed_methods, reason = "a test's root")]
    let signals = Par::install(&pool, |par| {
        let (ready, gathered) = std::sync::mpsc::channel();
        par.in_place_scope(|par, scope| {
            scope.spawn(move |_, _| ready.send(()).unwrap());
            [next_gathered(par, &gathered), next_gathered(par, &gathered)]
        })
    });
    drop(finish);
    assert_eq!(signals, [true, false]);
}

use bald_pe_write_link::parallel::alongside_image;
use bald_test_support_par::install;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
    mpsc,
};
use std::time::Duration;

#[test]
fn image_write_overlaps_pdb_and_joins_before_error() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let done = Arc::new(AtomicBool::new(false));
    let (started_tx, started_rx) = mpsc::channel();
    let (finish_tx, finish_rx) = mpsc::channel();
    let image_done = done.clone();
    let pdb_done = done.clone();
    let result: anyhow::Result<()> = install(&pool, move |par| {
        alongside_image(
            par,
            move |_| {
                started_tx.send(()).unwrap();
                finish_rx.recv_timeout(Duration::from_secs(10)).unwrap();
                image_done.store(true, Ordering::SeqCst);
                anyhow::bail!("image failure")
            },
            move || {
                started_rx.recv_timeout(Duration::from_secs(10)).unwrap();
                assert!(!pdb_done.load(Ordering::SeqCst));
                finish_tx.send(()).unwrap();
                anyhow::bail!("PDB failure")
            },
        )
    });
    assert!(done.load(Ordering::SeqCst));
    assert_eq!(result.unwrap_err().to_string(), "PDB failure");
}

#[test]
fn image_errors_propagate_in_single_worker_pool() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let result = install(&pool, |par| alongside_image(par, |_| anyhow::bail!("image failure"), || Ok(42)));
    assert_eq!(result.unwrap_err().to_string(), "image failure");
}

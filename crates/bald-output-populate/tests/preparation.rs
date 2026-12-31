use bald_output_populate::preparation::Preparation;

#[test]
fn only_a_running_worker_needs_layout_estimates() {
    let file = tempfile::tempfile().unwrap();
    let map = memmap2::MmapMut::map_anon(4096).unwrap();
    let held = Preparation::Mapped(file, map);
    assert!(!held.is_running());

    let ready = Preparation::Worker(bald_output_populate::Preparing::finished(held.join().unwrap()));
    assert!(!ready.is_running());

    let (release, wait) = std::sync::mpsc::channel();
    let worker = bald_execution::threads::spawn_with(ready.join().unwrap(), move |output| {
        let _ = wait.recv();
        output
    })
    .unwrap();
    let active = Preparation::Worker(worker);
    let running = active.is_running();
    release.send(()).unwrap();
    assert!(running);
    assert_eq!(active.join().unwrap().1.len(), 4096);
}

use super::{Plan, PopulatingMap, Worker};
use memmap2::MmapMut;
use std::io::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, UNIX_EPOCH};

#[test]
fn tail_preparation_preserves_bytes_and_honors_cancellation_on_a_partial_page() {
    let mut file = tempfile::tempfile().unwrap();
    let expected: Vec<u8> = (0..(2 << 20) + 17).map(|i| (i as u8).wrapping_mul(73).wrapping_add(3)).collect();
    file.write_all(&expected).unwrap();
    // SAFETY: file and mapping stay owned and are never resized before join.
    let mut map = unsafe { MmapMut::map_mut(&file).unwrap() };
    for cancel in [true, false] {
        let old = UNIX_EPOCH + Duration::from_secs(1_000_000_000);
        file.set_times(std::fs::FileTimes::new().set_modified(old)).unwrap();
        let mut active =
            PopulatingMap::start(map, expected.len(), Plan::Tail(4096 + 7), Arc::new(AtomicBool::new(cancel)));
        active.worker.as_mut().unwrap().handle.take().unwrap().join().unwrap();
        map = active.finish().unwrap();
        assert_eq!(&map[..], expected);
        if cancel {
            assert_eq!(file.metadata().unwrap().modified().unwrap(), old);
        }
    }
}

#[test]
fn visits_clipped_tail_first_skips_room_and_stops_between_chunks() {
    const CHUNK: usize = 2 << 20;
    let plan = Plan::Stored {
        content_end: CHUNK + 7,
        stored: vec![(0, 2 * CHUNK), (3 * CHUNK, usize::MAX)],
        rooms: vec![(3 * CHUNK, 4 * CHUNK)],
    };
    let mut chunks = Vec::new();
    let stop = AtomicBool::new(false);
    plan.visit(4 * CHUNK + 3, &stop, |offset, size| chunks.push((offset, size)));
    assert_eq!(chunks, [(CHUNK, CHUNK), (4 * CHUNK, 3), (0, CHUNK)]);
    chunks.clear();
    plan.visit(4 * CHUNK + 3, &stop, |offset, size| {
        chunks.push((offset, size));
        stop.store(true, Ordering::Relaxed);
    });
    assert_eq!(chunks, [(CHUNK, CHUNK)]);
}

#[test]
fn population_reports_worker_panics() {
    let mut output = PopulatingMap::new(MmapMut::map_anon(4096).unwrap(), 4096, None);
    output.worker = Some(Worker {
        stop: Arc::new(AtomicBool::new(false)),
        handle: Some(std::thread::spawn(|| panic!("population failed"))),
    });
    assert_eq!(output.finish().unwrap_err().to_string(), "output population worker panicked");
}

#[test]
fn dropping_an_unfinished_output_stops_and_joins_the_worker() {
    let (sent, done) = std::sync::mpsc::channel();
    let stop = Arc::new(AtomicBool::new(false));
    let cancel = stop.clone();
    let handle = std::thread::spawn(move || {
        while !cancel.load(Ordering::Relaxed) {
            std::thread::yield_now();
        }
        sent.send(()).unwrap();
    });
    let mut output = PopulatingMap::new(MmapMut::map_anon(4096).unwrap(), 4096, None);
    output.worker = Some(Worker { stop, handle: Some(handle) });
    drop(output);
    done.try_recv().unwrap();
}

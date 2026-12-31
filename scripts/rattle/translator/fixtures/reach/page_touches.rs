//! Reuse the released libraries without replacing any worker or mapping code.
use bald_arena_stock::{SIZE, stock, take};
use bald_memory_advice::reservation::{ARENA_ALIGNMENT, Reservation};
use bald_output_populate::{control::Control, fit_to_file, start};
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom};
use std::sync::Arc;
use std::time::{Duration, Instant};

const PAGE: usize = 4096;

fn arena(workers: usize, count: usize) {
    assert_eq!(SIZE, 32 << 20);
    assert_eq!(ARENA_ALIGNMENT, 2 << 20);
    stock(0, count);
    stock(workers, 0);
    assert!(take().is_none());
    stock(workers, count);
    let mut regions: Vec<Reservation> = Vec::new();
    let start = Instant::now();
    let mut pages = File::open("/proc/self/pagemap").unwrap();
    let mut table = vec![0u8; SIZE / PAGE * 8];
    for _ in 0..count {
        let base = loop {
            if let Some(addr) = take() {
                break addr;
            }
            assert!(start.elapsed().as_secs() < 20);
            std::thread::sleep(Duration::from_millis(1));
        };
        assert_ne!(base, 0);
        assert_eq!(base % ARENA_ALIGNMENT, 0);
        for prior in &regions {
            assert!(base.abs_diff(prior.address() as usize) >= SIZE);
        }
        // SAFETY: take transfers the complete, freshly mapped block to its
        // only consumer. Retain the owner until the last observation.
        let region = unsafe { Reservation::from_raw(base as *mut u8, SIZE) };
        // Check before reading any byte from the mapping. Only inspect
        // presence, swap, private anonymous and exclusive flags, never PFNs.
        let from = (base / PAGE * 8) as u64;
        assert_eq!(pages.seek(SeekFrom::Start(from)).unwrap(), from);
        table.fill(0);
        pages.read_exact(&mut table).unwrap();
        let mut resident = 0;
        for entry in table.chunks_exact(8) {
            if entry[7] & 0xe1 == 0x81 {
                resident += 1;
            }
        }
        assert_eq!(resident, SIZE / PAGE);
        // SAFETY: the owner is live and the helpers relinquished this block.
        let bytes = unsafe { std::slice::from_raw_parts(region.address(), SIZE) };
        assert!(bytes.iter().all(|&byte| byte == 0));
        regions.push(region);
    }
    assert!(take().is_none());
    println!("arena {} {} {}", workers, count, regions.len() * (SIZE / PAGE));
}

fn subject() -> File {
    OpenOptions::new().read(true).write(true).open("subject").unwrap()
}

fn output(case: &str, workers: usize, bytes: usize) {
    let mut file = subject();
    let span = if case == "grow" { bytes + 16 * PAGE } else { bytes };
    // SAFETY: the parent holds the only other file handle and neither changes
    // the file nor accesses it until exit. The growable map's extra pages
    // are outside the file and must stay untouched until the in-place shrink.
    let map = unsafe { memmap2::MmapOptions::new().len(span).map_mut(&file).unwrap() };
    let base = map.as_ptr() as usize;
    assert_eq!(file.seek(SeekFrom::Start(31)).unwrap(), 31);
    let control = match case {
        "grow" => Control::growable(span, bytes, subject()),
        "cancel" | "defer" => Control::new(bytes).with_deferred_start(),
        "fresh" | "reused" => Control::new(bytes),
        _ => panic!("unknown preparation case"),
    };
    let control = Arc::new(control);
    let job = start(file, map, control.clone(), workers, case == "reused");
    if case == "cancel" {
        control.stop();
    }
    if case == "cancel" || case == "defer" {
        control.resume();
    }
    let (mut file, map) = job.join().unwrap();
    assert!(!control.failed());
    assert_eq!(file.seek(SeekFrom::Current(0)).unwrap(), 31);
    assert_eq!(map.len(), span);
    let map = fit_to_file(&control, map);
    assert_eq!(map.len(), bytes);
    assert_eq!(map.as_ptr() as usize, base);
    // The parent checks holes and data before reading file contents.
    println!("{} {} {} {:#x}", case, workers, bytes, base);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let case = args.next().unwrap();
    let workers = args.next().unwrap().parse::<usize>().unwrap();
    let amount = args.next().unwrap().parse::<usize>().unwrap();
    assert!(args.next().is_none());
    if case == "arena" {
        arena(workers, amount);
    } else {
        output(&case, workers, amount);
    }
}

use bald_output_reservation::Reservation;

fn reserved(working: &std::path::Path) -> std::thread::JoinHandle<Option<std::fs::File>> {
    let file = std::fs::File::create(working).unwrap();
    std::thread::spawn(move || Some(file))
}

#[test]
fn the_held_file_is_taken_by_its_name_only() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    reservation.hold(&working, 0, reserved(&working));
    assert!(reservation.take(&dir.path().join(".other")).is_none());
    assert!(reservation.take(&working).is_some());
    assert!(reservation.take(&working).is_none());
    drop(reservation);
    assert!(working.exists(), "a taken reservation belongs to the output");
}

#[test]
fn an_unopened_reservation_is_removed() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    reservation.hold(&working, 0, reserved(&working));
    drop(reservation);
    assert!(!working.exists());
}

#[test]
fn discard_preserves_a_replacement_at_the_reserved_path() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let moved = dir.path().join("moved");
    let reservation = Reservation::default();
    reservation.hold(&working, 0, reserved(&working));
    std::fs::rename(&working, &moved).unwrap();
    std::fs::write(&working, b"replacement").unwrap();
    drop(reservation);
    assert_eq!(std::fs::read(working).unwrap(), b"replacement");
    assert!(moved.exists());
}

#[test]
fn a_failed_allocation_hands_back_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    reservation.hold(&working, 0, std::thread::spawn(|| None));
    assert!(reservation.take(&working).is_none());
}

#[test]
fn growth_extends_the_reserved_file_and_never_shrinks_it() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    assert_eq!(reservation.requested(), None);
    reservation.grow(1 << 20);
    assert_eq!(reservation.requested(), None, "nothing is held to grow");
    reservation.hold(&working, 4096, reserved(&working));
    reservation.grow(1 << 20);
    reservation.grow(8192);
    assert_eq!(reservation.requested(), Some(1 << 20));
    let file = reservation.take(&working).unwrap();
    #[cfg(target_os = "linux")]
    assert_eq!(file.metadata().unwrap().len(), 1 << 20);
    drop(file);
    assert!(working.exists());
}

#[test]
fn growth_of_a_failed_allocation_hands_back_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    reservation.hold(&working, 0, std::thread::spawn(|| None));
    reservation.grow(1 << 20);
    assert!(reservation.take(&working).is_none());
}

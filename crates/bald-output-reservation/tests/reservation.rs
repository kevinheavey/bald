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
    reservation.hold(&working, reserved(&working));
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
    reservation.hold(&working, reserved(&working));
    drop(reservation);
    assert!(!working.exists());
}

#[test]
fn a_failed_allocation_hands_back_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join(".out.bald-1");
    let reservation = Reservation::default();
    reservation.hold(&working, std::thread::spawn(|| None));
    assert!(reservation.take(&working).is_none());
}

#[test]
fn worker_scans_publish_dependency_metadata_to_the_link_owner() {
    let storage = bald_input_storage::LinkStorage::new();
    assert!(!storage.has_dependent_libraries());
    let worker = storage.clone();
    std::thread::spawn(move || worker.note_dependent_libraries()).join().unwrap();
    assert!(storage.has_dependent_libraries());
}

#[test]
fn only_an_installed_and_current_classifier_can_supply_name_codes() {
    let storage = bald_input_storage::LinkStorage::new();
    let worker = storage.clone();
    assert!(!storage.name_classes_current());
    storage.classify_names(Box::new(|_| 1));
    assert!(worker.name_classes_current());
    worker.invalidate_name_classes();
    assert!(!storage.name_classes_current());
    assert!(storage.name_classifier().is_none());
}

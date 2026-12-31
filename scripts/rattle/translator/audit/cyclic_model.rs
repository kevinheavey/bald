use loom::{
    cell::UnsafeCell,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    thread,
};
struct Item {
    value: Arc<UnsafeCell<usize>>,
    deaths: Arc<AtomicUsize>,
    link: __BaldCyclicObserver<Item>,
}
impl Item {
    fn check(&self) {
        self.value.with(|p| assert_eq!(unsafe { *p }, 101));
    }
}
impl Drop for Item {
    fn drop(&mut self) {
        assert!(self.link.upgrade().is_none());
        self.value.with_mut(|p| unsafe {
            assert_eq!(*p, 101);
            *p = 202;
        });
        assert_eq!(self.deaths.fetch_add(1, Relaxed), 0);
    }
}

fn publication() {
    let cell = Arc::new(UnsafeCell::new(0));
    let deaths = Arc::new(AtomicUsize::new(0));
    let mut handle = None;
    let root = __BaldCyclicOwner::new_cyclic(|weak: &__BaldCyclicObserver<Item>| {
        assert!(weak.upgrade().is_none());
        let remote = weak.clone();
        handle = Some(thread::spawn(move || {
            if let Some(live) = remote.upgrade() {
                live.check();
            }
        }));
        cell.with_mut(|p| unsafe { *p = 101 });
        Item { value: cell.clone(), deaths: deaths.clone(), link: weak.clone() }
    });
    root.check();
    drop(root);
    handle.unwrap().join().unwrap();
    assert_eq!(deaths.load(Relaxed), 1);
    cell.with(|p| assert_eq!(unsafe { *p }, 202));
}

fn retirement() {
    let cell = Arc::new(UnsafeCell::new(101));
    let deaths = Arc::new(AtomicUsize::new(0));
    let root = __BaldCyclicOwner::new_cyclic(|weak: &__BaldCyclicObserver<Item>| Item {
        value: cell.clone(),
        deaths: deaths.clone(),
        link: weak.clone(),
    });
    let watcher = __BaldCyclicOwner::downgrade(&root);
    let other = root.clone();
    let worker = thread::spawn(move || {
        other.check();
        drop(other);
    });
    root.check();
    drop(root);
    if let Some(w) = watcher.upgrade() {
        w.check();
    }
    worker.join().unwrap();
    assert!(watcher.upgrade().is_none());
    assert_eq!(deaths.load(Relaxed), 1);
    cell.with(|p| assert_eq!(unsafe { *p }, 202));
}

fn main() {
    let mut checks = [0, 0];
    for (i, run) in [publication as fn(), retirement].into_iter().enumerate() {
        let count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let sample = count.clone();
        let options = loom::model::Builder::new();
        assert!(
            options.max_permutations.is_none() && options.max_duration.is_none() && options.preemption_bound.is_none()
        );
        options.check(move || {
            run();
            sample.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        });
        checks[i] = count.load(std::sync::atomic::Ordering::Relaxed);
    }
    println!("models {:?}", checks);
}

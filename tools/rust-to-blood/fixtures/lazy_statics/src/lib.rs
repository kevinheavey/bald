use std::sync::LazyLock;
use std::sync::atomic::{AtomicU32, Ordering};

static PRIMES: LazyLock<Vec<u32>> = LazyLock::new(|| {
    let mut found: Vec<u32> = Vec::new();
    for n in 2..30 {
        if found.iter().all(|p| n % p != 0) {
            found.push(n);
        }
    }
    found
});

fn names() -> [String; 2] {
    ["a".to_owned(), "b".repeat(2)]
}

static NAMES: LazyLock<[String; 2]> = LazyLock::new(names);

pub fn is_prime(n: u32) -> bool {
    PRIMES.contains(&n)
}

pub fn sum(times: usize) -> u32 {
    let mut sum = 0;
    for _ in 0..times {
        sum += PRIMES.iter().sum::<u32>();
    }
    sum
}

pub fn shown() -> String {
    let [first, second] = &*NAMES;
    format!("{first}{second}{}", NAMES.len())
}

/// Its function reads another one.
pub fn most() -> u64 {
    static MOST: LazyLock<u64> = LazyLock::new(|| u64::from(PRIMES[PRIMES.len() - 1]) << 3);
    *MOST
}

/// Written out where it is called, as the value is made there.
pub fn lent() -> &'static [u32] {
    &PRIMES
}

/// The same inside something else.
pub fn kept(more: usize) -> (&'static [u32], usize) {
    (&PRIMES[..], more)
}

static COUNT: AtomicU32 = AtomicU32::new(0);
static COUNTED: LazyLock<u32> = LazyLock::new(|| COUNT.fetch_add(1, Ordering::Relaxed));

/// The function runs only once.
pub fn counted() -> u32 {
    *COUNTED + *COUNTED
}

static CHANGED: LazyLock<AtomicU32> = LazyLock::new(|| AtomicU32::new(4));

/// It keeps what is written to it.
pub fn changed() -> u32 {
    CHANGED.fetch_add(1, Ordering::Relaxed)
}

static WORDS: LazyLock<usize> = LazyLock::new(|| std::env::args().count());

/// The function asks for something outside.
pub fn asks() -> usize {
    *WORDS
}

#[test]
fn values() {
    assert!(is_prime(29) && !is_prime(27));
    assert_eq!(sum(2), 258);
    assert_eq!(shown(), "abb2");
    assert_eq!(most(), 232);
    assert_eq!(lent()[1..3], [3, 5]);
    assert_eq!(kept(4).0.len() + kept(4).1, 14);
}

//! Exercise generated dispatch through real error objects, including Bald's
//! private category marker. Run with audit/error_views.py.
use anyhow::{Context, Error};
use bald_error_core::{Error as LinkError, ErrorKind, mark, marker_kind, peek};
use std::error::Error as StdError;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

// Each value owns one bit. A missing bit indicates a leak, a repeated
// bit a double drop. Successful downcasts must drop only the other two.
struct Count {
    flags: Arc<AtomicUsize>,
    id: usize,
}

impl Count {
    fn new(flags: &Arc<AtomicUsize>, id: usize) -> Self {
        Self { flags: Arc::clone(flags), id }
    }
}

impl Drop for Count {
    fn drop(&mut self) {
        let mask = 1usize << self.id;
        let previous = self.flags.fetch_or(mask, Ordering::SeqCst);
        assert_eq!(previous & mask, 0);
    }
}

// The object header and the payload need different alignments.
#[repr(align(32))]
struct Problem(u32, Count);

impl fmt::Debug for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Problem({})", self.0)
    }
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bad section {}", self.0)
    }
}

impl StdError for Problem {}

struct Stage(u32, Count);

impl fmt::Debug for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Stage({})", self.0)
    }
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "stage {}", self.0)
    }
}

struct File(Count);

impl fmt::Debug for File {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("File")
    }
}

impl fmt::Display for File {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("input.o")
    }
}

fn verify(e: &mut Error, number: u32) {
    assert_eq!(e.downcast_ref::<Problem>().unwrap().0, number);
    assert_eq!(e.downcast_ref::<Stage>().unwrap().0, 13);
    assert_eq!(e.downcast_ref::<File>().unwrap().0.id, 2);
    assert!(e.is::<Problem>() && e.is::<File>() && e.is::<Stage>());
    assert!(!e.is::<u64>());
    assert!(e.downcast_mut::<u64>().is_none());
    assert_eq!(e.downcast_mut::<Stage>().unwrap().1.id, 1);
    let p = e.downcast_mut::<Problem>().unwrap();
    assert_eq!(p.1.id, 0);
    p.0 += 1;
    let detail = format!("bad section {}", number + 1);
    assert_eq!(e.root_cause().to_string(), detail);
    assert_eq!(e.to_string(), "input.o");
    assert_eq!(format!("{:#}", e), format!("input.o: stage 13: {}", detail));
    let mut c = e.chain();
    assert_eq!(c.len(), 3);
    assert_eq!(c.next().unwrap().to_string(), "input.o");
    assert_eq!(c.next_back().unwrap().to_string(), detail);
    assert_eq!(c.next().unwrap().to_string(), "stage 13");
    assert!(c.next().is_none());
    let shared: &(dyn StdError + Send + Sync + 'static) = &**e;
    assert_eq!(shared.to_string(), "input.o");
    let other: &(dyn StdError + 'static) = e.as_ref();
    assert_eq!(other.source().unwrap().to_string(), "stage 13");
    let writable: &mut (dyn StdError + Send + Sync + 'static) = &mut **e;
    assert_eq!(writable.to_string(), "input.o");
}
// Two constructors crossed with six ways of consuming the chain.
fn ownership(number: u32, mode: usize) {
    let flags = Arc::new(AtomicUsize::new(0));
    let base = Problem(number, Count::new(&flags, 0));
    let stage = Stage(13, Count::new(&flags, 1));
    let cause = if mode & 1 == 0 {
        Error::new(base).context(stage)
    } else {
        Result::<(), Problem>::Err(base).context(stage).unwrap_err()
    };
    let mut e = cause.context(File(Count::new(&flags, 2)));
    verify(&mut e, number);
    let e = e.downcast::<u64>().unwrap_err();
    assert_eq!(flags.load(Ordering::SeqCst), 0);
    assert_eq!(e.downcast_ref::<Problem>().unwrap().0, number + 1);
    match mode >> 1 {
        0 => drop(e),
        1 => {
            let owned = e.downcast::<Problem>().unwrap();
            assert_eq!(flags.load(Ordering::SeqCst), 6);
            assert_eq!(owned.0, number + 1);
            drop(owned);
        }
        2 => {
            let owned = e.downcast::<Stage>().unwrap();
            assert_eq!(flags.load(Ordering::SeqCst), 5);
            assert_eq!(owned.0, 13);
            drop(owned);
        }
        3 => {
            let owned = e.downcast::<File>().unwrap();
            assert_eq!(flags.load(Ordering::SeqCst), 3);
            drop(owned);
        }
        4 => {
            let boxed = e.into_boxed_dyn_error();
            assert_eq!(boxed.to_string(), "input.o");
            assert_eq!(flags.load(Ordering::SeqCst), 0);
            drop(boxed);
        }
        _ => {
            let boxed = e.reallocate_into_boxed_dyn_error_without_backtrace();
            assert_eq!(boxed.to_string(), "input.o");
            assert_eq!(flags.load(Ordering::SeqCst), 0);
            drop(boxed);
        }
    }
    assert_eq!(flags.load(Ordering::SeqCst), 7);
}

fn category(index: usize) -> ErrorKind {
    match index {
        0 => ErrorKind::InvalidInvocation,
        1 => ErrorKind::InvalidInput,
        2 => ErrorKind::SymbolResolution,
        3 => ErrorKind::FatalWarnings,
        4 => ErrorKind::UnsupportedFeature,
        5 => ErrorKind::Environment,
        6 => ErrorKind::InternalInvariant,
        _ => ErrorKind::Cancelled,
    }
}

fn linker(inner: usize, outer: usize, mode: usize) {
    let flags = Arc::new(AtomicUsize::new(0));
    let kind = category(inner);
    let number = (inner * 8 + outer) as u32;
    let original = Problem(number, Count::new(&flags, 0));
    let typed = mark(kind, Error::new(original).context("symbols"));
    assert_eq!(typed.kind(), kind);
    let first: &(dyn StdError + 'static) = &typed;
    assert_eq!(marker_kind(first), Some(kind));
    let source = peek(first).unwrap();
    let marker: &(dyn StdError + 'static) = source.as_ref();
    assert_eq!(marker_kind(marker), Some(kind));
    assert_eq!(peek(marker).unwrap().downcast_ref::<Problem>().unwrap().0, number);
    let detail = format!("bad section {}", number);
    assert_eq!(marker.source().unwrap().to_string(), detail);
    assert_eq!(format!("{:#}", typed), format!("symbols: {}", detail));
    let repeated = match mode {
        0 => typed.into_anyhow(),
        1 => typed.into_anyhow().context("input.o"),
        2 => Result::<(), LinkError>::Err(typed).with_context(|| "input.o").unwrap_err(),
        _ => Error::new(typed).context("input.o"),
    };
    let code = mark(category(outer), repeated);
    assert_eq!(code.kind(), kind);
    let prefix = if mode == 0 { "symbols" } else { "input.o" };
    assert_eq!(code.to_string(), prefix);
    let full = if mode == 0 { format!("symbols: {}", detail) } else { format!("input.o: symbols: {}", detail) };
    assert_eq!(format!("{:#}", code), full);
    let chain = code.into_anyhow();
    assert_eq!(chain.root_cause().to_string(), detail);
    assert_eq!(flags.load(Ordering::SeqCst), 0);
    println!("{} {} {} {} {:?}", inner, outer, mode, kind, full);
    drop(chain);
    assert_eq!(flags.load(Ordering::SeqCst), 1);
}

fn foreign_box() {
    let flags = Arc::new(AtomicUsize::new(0));
    let typed: Box<dyn StdError + Send + Sync + 'static> = Box::new(Problem(77, Count::new(&flags, 0)));
    let e = Error::from_boxed(typed);
    assert_eq!(e.to_string(), "bad section 77");
    assert!(!e.is::<Problem>());
    let saved = e.downcast::<Box<dyn StdError + Send + Sync + 'static>>().unwrap();
    assert_eq!(flags.load(Ordering::SeqCst), 0);
    assert_eq!(saved.to_string(), "bad section 77");
    drop(saved);
    assert_eq!(flags.load(Ordering::SeqCst), 1);
}

fn message() {
    let e = anyhow::anyhow!("section {}", 12);
    assert_eq!(e.to_string(), "section 12");
    let mut owned = Error::msg(String::from("detail"));
    owned.downcast_mut::<String>().unwrap().push('!');
    assert_eq!(owned.downcast::<String>().unwrap(), "detail!");
    let missing = Option::<usize>::None.context("missing").unwrap_err();
    assert_eq!(missing.to_string(), "missing");
}

fn shared() {
    let flags = Arc::new(AtomicUsize::new(0));
    let cause = Error::new(Problem(41, Count::new(&flags, 0))).context("input.o");
    let owner = Arc::new(cause);
    let mut workers = Vec::new();
    for _ in 0..4 {
        let reader = Arc::clone(&owner);
        workers.push(std::thread::spawn(move || {
            for _ in 0..128 {
                assert_eq!(reader.downcast_ref::<Problem>().unwrap().0, 41);
                let leaf = reader.root_cause();
                assert_eq!(leaf.downcast_ref::<Problem>().unwrap().0, 41);
                assert_eq!(format!("{:#}", reader), "input.o: bad section 41");
            }
        }));
    }
    for worker in workers {
        worker.join().unwrap();
    }
    assert_eq!(flags.load(Ordering::SeqCst), 0);
    drop(owner);
    assert_eq!(flags.load(Ordering::SeqCst), 1);
}

fn input_failure() {
    let source = std::io::Error::other("short file");
    let e = Error::new(source).context(String::from("opening input.o"));
    assert!(e.chain().any(|d| d.downcast_ref::<std::io::Error>().is_some()));
    let typed = mark(ErrorKind::Environment, e);
    assert_eq!(typed.kind(), ErrorKind::Environment);
    assert_eq!(format!("{:#}", typed), "opening input.o: short file");
    assert!(peek(&std::io::Error::other("plain")).is_none());
    let got = Result::<u32, std::io::Error>::Ok(13).with_context(|| -> &'static str { panic!("eager context") });
    assert_eq!(got.unwrap(), 13);
}

fn send_sync<T: Send + Sync>() {}

fn main() {
    shared();
    input_failure();
    send_sync::<LinkError>();
    assert_eq!(std::mem::size_of::<LinkError>(), 8);
    assert_eq!(std::mem::align_of::<LinkError>(), 8);
    assert_eq!(std::mem::size_of::<Option<LinkError>>(), 8);
    assert_eq!(std::mem::align_of::<Option<LinkError>>(), 8);
    for i in 0..8 {
        for j in 0..8 {
            for mode in 0..4 {
                linker(i, j, mode);
            }
        }
    }
    foreign_box();
    message();
    send_sync::<Error>();
    assert_eq!(std::mem::size_of::<Error>(), 8);
    assert_eq!(std::mem::align_of::<Error>(), 8);
    assert_eq!(std::mem::size_of::<Option<Error>>(), 8);
    assert_eq!(std::mem::align_of::<Option<Error>>(), 8);
    for i in 0..32 {
        for mode in 0..12 {
            ownership(i, mode);
        }
    }
    let task = std::thread::spawn(|| Error::msg("thread"));
    let got = task.join().unwrap();
    assert_eq!(got.downcast::<&'static str>().unwrap(), "thread");
    println!("384 ownership cases, 256 category chains, 512 shared reads");
}

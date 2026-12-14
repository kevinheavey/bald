// A stable file between open and read, including short reads and I/O
// failures. The production gate decides whether publication is allowed.
use ::std::cell::Cell;
include!("base.rs");

struct CachePaths {
    base: Entry,
}

struct Entry {
    opens: bool,
    metadata: bool,
    regular: bool,
    len: u64,
    header: [u8; 8],
    readable: bool,
    read: Cell<bool>,
}

type Result<T> = core::result::Result<T, ()>;

mod conflict {
    pub(super) fn not_a_cache(_: &super::Entry) {}
}

mod std {
    pub(super) mod io {
        pub(crate) trait Read {
            fn read_exact(&mut self, output: &mut [u8; 8]) -> Result<(), ()>;
        }
    }

    pub(super) mod fs {
        use super::super::Entry;

        pub(crate) struct File<'a>(&'a Entry);
        impl<'a> File<'a> {
            pub(crate) fn open(entry: &'a Entry) -> Result<Self, ()> {
                entry.opens.then_some(Self(entry)).ok_or(())
            }
            pub(crate) fn metadata(&self) -> Result<&Entry, ()> {
                self.0.metadata.then_some(self.0).ok_or(())
            }
        }
        impl super::io::Read for File<'_> {
            fn read_exact(&mut self, output: &mut [u8; 8]) -> Result<(), ()> {
                assert!(!self.0.read.replace(true));
                // Even a failed read can have modified its destination.
                *output = self.0.header;
                (self.0.readable && self.0.len >= 8).then_some(()).ok_or(())
            }
        }
    }
}

impl Entry {
    fn is_file(&self) -> bool {
        self.regular
    }
    fn len(&self) -> u64 {
        self.len
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn explicit_cache_replacement_requires_a_complete_signature() {
    let paths = CachePaths {
        base: Entry {
            opens: kani::any(),
            metadata: kani::any(),
            regular: kani::any(),
            len: kani::any(),
            header: kani::any(),
            readable: kani::any(),
            read: Cell::new(false),
        },
    };
    let entry = &paths.base;
    let allowed = paths.check_base().is_ok();
    let regular = entry.opens && entry.metadata && entry.regular;
    let protected = regular && entry.len > 0;
    let word = u64::from_be_bytes(entry.header);
    let cache = matches!(word, 0x4241_4c44_4843_4500 | 0x4241_4c44_4843_4600);
    let recognized = entry.len >= 8 && entry.readable && cache;
    assert!(entry.read.get() == protected);
    assert!(allowed == (!protected || recognized));
    kani::cover!(regular && entry.len == 0 && allowed, "empty placeholder");
    kani::cover!(regular && entry.len == 7 && entry.readable && cache && !allowed, "truncated header");
    kani::cover!(regular && entry.len >= 8 && !entry.readable && cache && !allowed, "failed read");
    kani::cover!(protected && entry.readable && entry.len >= 8 && !cache && !allowed, "foreign file");
    kani::cover!(protected && allowed && entry.header[6] == b'E', "existing E cache");
    kani::cover!(protected && allowed && entry.header[6] == b'F', "existing F cache");
}

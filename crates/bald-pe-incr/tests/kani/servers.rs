// Run the object-change gate through the production compiler-PDB verifier.
// The linked PDB records one server, one GUID byte and one type record.
// Reader and prefix operations model those fields rather than MSF blocks.
type Result<T> = core::result::Result<T, u8>;
type Miss = u8;

macro_rules! format {
    ($($args:tt)*) => {{
        let _ = format_args!($($args)*);
        1u8
    }};
}
mod anyhow {
    macro_rules! diagnostic {
        ($message:literal) => {
            1u8
        };
    }
    pub(super) use diagnostic as anyhow;
}

mod bald_par {
    pub(crate) struct Par;
}
mod bald_pdb_msf {
    pub(super) mod msf {
        use super::super::{Result, bald_par::Par};

        pub(crate) struct Reader<'a>(&'a [u8]);
        impl<'a> Reader<'a> {
            pub(crate) fn new(data: &'a [u8]) -> Result<Self> {
                Ok(Self(data))
            }
            pub(crate) fn with_file(self, _: ()) -> Self {
                self
            }
            pub(crate) fn stream(&self, _: &Par, index: usize) -> Result<Option<&'a [u8]>> {
                assert!(index == 1 || index == 2);
                Ok(Some(self.0))
            }
        }
    }
}
mod bald_pdb_incremental_servers {
    use super::{Result, bald_par, bald_pdb_msf};

    trait Context<T> {
        fn context(self, _: &str) -> Result<T>;
    }
    impl<T> Context<T> for Option<T> {
        fn context(self, _: &str) -> Result<T> {
            self.ok_or(1)
        }
    }

    fn named_stream(_: &[u8], _: &[u8]) -> Result<Option<usize>> {
        Ok(Some(2))
    }

    mod servers {
        pub(super) const STREAM: &str = "maps";
        pub(super) struct Entry {
            pub(super) path: &'static str,
            pub(super) guid: u8,
            pub(super) counts: usize,
            pub(super) digest: u8,
        }
        pub(super) struct Directory([Entry; 1]);
        impl Directory {
            pub(super) fn entries(&self) -> &[Entry] {
                &self.0
            }
        }
        pub(super) fn parse(stream: &[u8]) -> Option<Directory> {
            Some(Directory([Entry { path: "a", guid: stream[0], counts: 1, digest: stream[1] }]))
        }
    }

    struct ServerStreams {
        guid: u8,
    }
    impl ServerStreams {
        fn read_prefix(_: &bald_par::Par, bytes: &[u8], count: usize) -> Result<(Self, Option<u8>)> {
            assert!(count == 1);
            Ok((Self { guid: *bytes.first().ok_or(1u8)? }, bytes.get(1).copied()))
        }
    }

    macro_rules! ensure {
        ($condition:expr, $message:literal) => {
            if !$condition {
                return Err(1);
            }
        };
    }

    include!("../../../bald-pdb-incremental-servers/src/unchanged.rs");
}

struct Pdb<'a> {
    bytes: &'a [u8],
    file: Option<()>,
}

fn unchanged(
    found: &[()],
    removed: &[()],
    gone: &[()],
    servers: &[(&str, &[u8])],
    pdb: Option<Pdb<'_>>,
) -> Result<bool> {
    let par = &bald_par::Par;
    let unchanged = include!("../../src/server_changes.rs");
    Ok(unchanged)
}

#[kani::proof]
#[kani::unwind(4)]
fn no_object_edits_still_require_valid_compiler_pdb_growth() {
    let old: [u8; 2] = kani::any();
    let now: [u8; 3] = kani::any();
    let length = kani::any::<u8>() & 3;
    let used: bool = kani::any();
    let has_server: bool = kani::any();
    let has_pdb: bool = kani::any();
    let server = (if used { "a" } else { "b" }, &now[..length as usize]);
    let servers = has_server.then_some(server);
    let pdb = has_pdb.then_some(Pdb { bytes: &old, file: kani::any() });
    let (edited, removed, gone): (bool, bool, bool) = kani::any();
    let one = |present: bool| if present { &[()][..] } else { &[][..] };
    let result = unchanged(one(edited), one(removed), one(gone), servers.as_slice(), pdb);

    let none = !edited && !removed && !gone;
    let preserved = length >= 2 && old[0] == now[0] && old[1] == now[1];
    let shared = none && has_server && has_pdb && used;
    let refuse = !edited && has_server && (removed || gone) || shared && !preserved;
    assert!(result.is_err() == refuse);
    assert!(result.ok() == (!refuse).then_some(none));
    kani::cover!(shared && preserved && length == 3, "other link appended a type");
    kani::cover!(shared && old[0] == now[0] && old[1] != now[1] && length >= 2, "old record rewritten");
    kani::cover!(shared && old[0] != now[0] && length == 3, "new compiler PDB GUID");
    kani::cover!(shared && length == 1, "missing old record");
    kani::cover!(none && has_server && has_pdb && !used && length == 0, "unused damaged server ignored");
    kani::cover!(has_server && !edited && removed, "removal without selected objects");
}

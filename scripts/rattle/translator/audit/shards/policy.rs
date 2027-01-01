// Keep the two values fixed for this object, as selected by the caller.
// Hold decoded data in the focused client until both views are dropped.
// The real LinkStorage owner and arena are used only in the Cargo process.
struct Policy {
    defer: bool,
    overlap: bool,
}

impl Policy {
    fn defer_debug(&self) -> bool {
        self.defer
    }
    fn overlap_debug(&self) -> bool {
        self.overlap
    }
}

fn policy(defer: bool, overlap: bool) -> Policy {
    Policy { defer, overlap }
}

fn with_object<T>(_: &bald_par::Par, data: &[u8], f: impl FnOnce(&bald_par::Par) -> T) -> T {
    with_pool(data, f)
}

#[derive(Clone, Debug)]
enum Ready<'a> {
    Borrowed(&'a [u8]),
    Decoded(std::sync::Arc<Vec<u8>>),
}

impl Ready<'_> {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Borrowed(bytes) => bytes,
            Self::Decoded(decoded) => decoded,
        }
    }
}

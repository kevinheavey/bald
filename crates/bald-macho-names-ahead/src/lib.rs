//! Interning a Mach-O link's symbol names while the link goes on.
//!
//! Interning is serial, and on a large link takes longer than the atom split
//! it ran beside, so one core finished it alone. The names are final once
//! the archive members are chosen, before the libraries are read; a thread
//! of its own starts there.
use bald_macho_input::{MachoObject, SymbolName};
use bald_macho_names::{NameId, NameTable, ObjectNames, ObjectNamesBuilder, shared::Shared};
use rayon::iter::ParallelIterator as _;
use std::sync::mpsc::{Receiver, sync_channel};
use std::thread::Scope;

/// Symbols from which a thread is started: fewer are interned in less time
/// than the split takes.
const MIN_SYMBOLS: usize = 1 << 15;

/// Symbols from which `THREADS` threads intern: one would finish well after
/// the split. For fewer, the threads only slow the split down.
const MIN_SHARED: usize = 3 << 18;
const THREADS: usize = 3;

/// Every input symbol's name, interned in input order.
pub struct Interned<'link> {
    pub names: NameTable<'link>,
    pub object_names: ObjectNames,
    /// Names that may be `section$` or `segment$` bound references.
    pub boundary_names: Vec<(NameId, &'link [u8])>,
}

/// The names of `objects`, being interned or not started.
#[derive(Default)]
pub struct Ahead<'link>(Option<Receiver<Interned<'link>>>);

impl<'link> Ahead<'link> {
    /// Start interning the names of `objects` if the link is large and may
    /// use another thread. The objects and their symbols' names must not
    /// change afterwards; anything else about them may.
    pub fn start<'scope>(par: &bald_par::Par, scope: &'scope Scope<'scope, '_>, objects: &[MachoObject<'link>]) -> Self
    where
        'link: 'scope,
    {
        let symbols: usize = objects.iter().map(|object| object.symbols.len()).sum();
        if symbols < MIN_SYMBOLS || bald_execution::parallelism() < 2 || rayon::current_num_threads() < 2 {
            return Self(None);
        }
        let shared = symbols >= MIN_SHARED && rayon::current_num_threads() >= 2 * THREADS;
        let symbol_names = symbol_names(par, objects);
        let (send, interned) = sync_channel(1);
        let started = std::thread::Builder::new().spawn_scoped(scope, move || {
            // The link may have failed and dropped the receiver.
            let _ = send.send(if shared { intern_shared(&symbol_names) } else { intern(&symbol_names) });
        });
        Self(started.is_ok().then_some(interned))
    }

    /// The names of `objects`, interned beside `split` if not before.
    pub fn finish<T: Send>(
        self,
        par: &bald_par::Par,
        objects: &mut [MachoObject<'link>],
        split: impl FnOnce(&bald_par::Par, &mut [MachoObject<'link>]) -> T + Send,
    ) -> (Interned<'link>, T) {
        let Some(ahead) = self.0 else {
            let symbol_names = symbol_names(par, objects);
            return par.join(|_| intern(&symbol_names), |par| split(par, objects));
        };
        let t = std::time::Instant::now();
        let done = split(par, objects);
        eprintln!("LAP split {:.2}", t.elapsed().as_secs_f64() * 1e3);
        let got = ahead.recv().expect("interning Mach-O names panicked");
        eprintln!("LAP waited {:.2}", t.elapsed().as_secs_f64() * 1e3);
        (got, done)
    }
}

/// Copies of what interning reads, leaving the objects free to change.
fn symbol_names<'link>(par: &bald_par::Par, objects: &[MachoObject<'link>]) -> Vec<Vec<SymbolName<'link>>> {
    par.iter(objects).map(MachoObject::symbol_names).collect()
}

fn is_boundary(name: &[u8]) -> bool {
    name.starts_with(b"section$") || name.starts_with(b"segment$")
}

/// `intern`, from `THREADS` threads.
fn intern_shared<'link>(symbol_names: &[Vec<SymbolName<'link>>]) -> Interned<'link> {
    let mut starts = Vec::with_capacity(symbol_names.len() + 1);
    let mut symbols = 0;
    starts.push(symbols);
    for object in symbol_names {
        symbols += object.len();
        starts.push(symbols);
    }
    let shared = Shared::new(symbol_names.concat());
    let boundaries = std::thread::scope(|scope| {
        // Without another thread this one inserts everything.
        let others: Vec<_> = (1..THREADS)
            .filter_map(|_| std::thread::Builder::new().spawn_scoped(scope, || shared.work(is_boundary)).ok())
            .collect();
        let mut boundaries = shared.work(is_boundary);
        for other in others {
            boundaries.extend(other.join().expect("interning Mach-O names panicked"));
        }
        boundaries
    });
    let (names, object_names, boundary_names) = shared.finish(starts, boundaries);
    Interned { names, object_names, boundary_names }
}

fn intern<'link>(symbol_names: &[Vec<SymbolName<'link>>]) -> Interned<'link> {
    let symbols = symbol_names.iter().map(Vec::len).sum();
    // Most symbols repeat a name: half the count bounds a large link's
    // distinct names without regrowing.
    let mut names = NameTable::with_capacity(symbols / 2);
    let mut object_names = ObjectNamesBuilder::with_capacity(symbol_names.len(), symbols);
    let mut boundary_names = Vec::new();
    for object in symbol_names {
        let mut row = object_names.start_object();
        for &symbol in object {
            let id = names.intern_hashed_unchecked(symbol);
            let name = symbol.bytes();
            row.push(id);
            if is_boundary(name) {
                boundary_names.push((id, name));
            }
        }
    }
    Interned { names, object_names: object_names.finish(), boundary_names }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_ids::InputSymbolId;

    /// An arm64 object of undefined symbols alone, named as given.
    fn object(names: &[String]) -> Vec<u8> {
        let (mut symbols, mut strings) = (Vec::new(), vec![0u8]);
        for name in names {
            symbols.extend((strings.len() as u32).to_le_bytes());
            symbols.extend([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            strings.extend(name.as_bytes());
            strings.push(0);
        }
        let symbols_at = 32 + 24;
        let header = [0xfeed_facf, 0x0100_000c, 0, 1, 1, 24, 0, 0];
        let symtab = [2, 24, symbols_at, names.len() as u32, symbols_at + symbols.len() as u32, strings.len() as u32];
        let mut bytes: Vec<u8> = header.into_iter().chain(symtab).flat_map(u32::to_le_bytes).collect();
        bytes.extend(symbols);
        bytes.extend(strings);
        bytes
    }

    #[test]
    #[expect(clippy::disallowed_methods, reason = "a root: a test installs its own pool")]
    fn names_interned_ahead_are_those_interned_beside_the_split() {
        let count = MIN_SYMBOLS / 2 + 1;
        let name = |i: usize| if i % 1000 == 7 { format!("section$start$__TEXT$s{i}") } else { format!("_n{i}") };
        // The second object repeats half of the first one's names.
        let bytes: Vec<_> =
            [0, count / 2].map(|from| object(&(from..from + count).map(name).collect::<Vec<_>>())).into();
        let parse = || -> Vec<_> {
            (bytes.iter()).map(|bytes| bald_macho_input::parse_bytes("a.o".into(), bytes).unwrap()).collect()
        };
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        bald_par::Par::install(&pool, |par| {
            let mut objects = parse();
            let clear = |_: &bald_par::Par, objects: &mut [MachoObject<'_>]| {
                objects.iter_mut().for_each(|object| object.symbols.clear());
            };
            let (beside, ()) = Ahead::default().finish(par, &mut objects, clear);
            let mut objects = parse();
            let ahead = std::thread::scope(|scope| {
                let ahead = Ahead::start(par, scope, &objects);
                assert_eq!(ahead.0.is_some(), bald_execution::parallelism() > 1);
                ahead.finish(par, &mut objects, clear).0
            });
            let shared = intern_shared(&symbol_names(par, &parse()));
            assert_eq!(shared.names.len(), beside.names.len());
            assert_eq!(shared.boundary_names, beside.boundary_names);
            assert_eq!(ahead.names.len(), count + count / 2);
            assert_eq!(ahead.names.len(), beside.names.len());
            assert_eq!(ahead.boundary_names, beside.boundary_names);
            assert!(!ahead.boundary_names.is_empty());
            for (object, from) in [0, count / 2].into_iter().enumerate() {
                for symbol in 0..count {
                    let at = InputSymbolId::from_indices_unchecked(object, symbol);
                    let id = ahead.object_names.get(at);
                    assert_eq!(id, beside.object_names.get(at));
                    assert_eq!(id, shared.object_names.get(at));
                    assert_eq!(&ahead.names[id], name(from + symbol).as_bytes());
                }
            }
        });
    }
}

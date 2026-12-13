#![forbid(unsafe_code)]

use bald_coff::CoffObject;
use bald_pe_incr_state::state::State;
use std::collections::BTreeMap;
use std::path::PathBuf;

/// How the frontend's read of a selected object is bound to the patch's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    /// From a file whose identity the cache proves unchanged: what the state
    /// recorded.
    Recorded,
    /// Its contents' digest.
    Digest([u8; 16]),
    /// A member of the regular archive at this position in `archives`,
    /// whose bytes `matches` requires to be those the patch read: the
    /// patch's own comparison of that archive's members holds for these.
    Member(usize),
}

pub struct Selected<'a> {
    /// Each object, with how its read is bound to the patch's.
    objects: Vec<(String, Read)>,
    /// The archives the frontend read, compared with the patch's reads only
    /// where those changed: hashing them all took 0.13 s for Debug clang.
    archives: Vec<(String, &'a [u8])>,
    imports: Vec<Vec<u8>>,
}
fn semantic(name: &str) -> bool {
    // Backend spare slots are constant; auto-import state has its own ledger.
    !matches!(
        bald_coff_types::SyntheticObject::of(name),
        Some(bald_coff_types::SyntheticObject::Incremental | bald_coff_types::SyntheticObject::AutoImport)
    )
}
/// The object the linker compiles from the link's resources. It owns
/// symbols like an input, but no frontend selection contains it: it is
/// made after archive selection, from inputs selection cannot change.
pub fn linker_made(name: &str) -> bool {
    bald_coff_types::SyntheticObject::Resources.is(name)
}
impl<'a> Selected<'a> {
    pub fn owner_names(&self) -> impl Iterator<Item = &str> {
        self.objects.iter().map(|o| o.0.as_str())
    }
    pub fn has_imports(&self) -> bool {
        !self.imports.is_empty()
    }
    /// `unchanged`: whether an input file still has the identity the cache
    /// recorded for it, read when the link loaded it.
    pub fn capture(
        par: &bald_par::Par,
        objects: &[CoffObject<'_>],
        paths: &[PathBuf],
        data: &[&'a [u8]],
        imports: &[bald_coff_archive::ShortImport],
        unchanged: &(dyn Fn(&std::path::Path) -> bool + Sync),
    ) -> Self {
        use rayon::prelude::*;
        // An object's input: a loose object's path, or its archive's.
        let files: std::collections::HashMap<String, &std::path::Path> =
            (paths.iter()).map(|path| (bald_input_file_name::of_path(path).into_owned(), path.as_path())).collect();
        let file =
            |name: &str| files.get(name).or_else(|| files.get(name.strip_suffix(')')?.rsplit_once('(')?.0)).copied();
        let archives: Vec<_> = (paths.iter().zip(data)).filter(|(_, d)| bald_coff_archive::is_archive(d)).collect();
        // A thin archive's bytes do not hold its members'. A changed archive
        // of 4 MiB or more is always among the patch's reads (relinks map
        // it rather than hash it); a small one may not be, and is cheap.
        let regular: std::collections::HashMap<&std::path::Path, usize> = (archives.iter().enumerate())
            .filter(|(_, (_, d))| d.starts_with(b"!<arch>\n") && d.len() >= 4 << 20)
            .map(|(at, (path, _))| (path.as_path(), at))
            .collect();
        Self {
            imports: bald_pe_guid::codec::fields(imports),
            // Digests of the rest: hundreds of megabytes in Debug links.
            objects: par
                .iter(objects)
                .filter(|o| semantic(&o.name))
                .map(|o| {
                    let read = match file(&o.name) {
                        Some(path) if unchanged(path) => Read::Recorded,
                        Some(path) if let Some(&at) = regular.get(path).filter(|_| !files.contains_key(&o.name)) => {
                            Read::Member(at)
                        }
                        _ => Read::Digest(bald_pe_write_plan::coff_content_digest(o)),
                    };
                    (o.name.clone(), read)
                })
                .collect(),
            archives: archives.into_iter().map(|(p, d)| (p.display().to_string(), *d)).collect(),
        }
    }
    /// Membership and order are exact. Bind any relaxed index proof to the
    /// frontend's bytes; a concurrent archive edit must not borrow its result.
    pub fn matches<D: AsRef<[u8]>>(&self, par: &bald_par::Par, state: &State, changed: &BTreeMap<String, D>) -> bool {
        let names = if has_order(state) {
            ordered_indices(state).is_some_and(|indices| {
                names_match(&self.objects, indices.into_iter().map(|i| state.objects[i].name.as_str()))
            })
        } else {
            names_match(&self.objects, state.objects.iter().map(|o| o.name.as_str()))
        };
        names
            && state.archives.iter().map(|a| a.0.as_str()).eq(self.archives.iter().map(|a| a.0.as_str()))
            && self.archives.iter().enumerate().all(|(at, (name, read))| match changed.get(name) {
                Some(bytes) => same(par, bytes.as_ref(), read),
                // Its members' reads are bound to the patch's through it.
                None => !self.objects.iter().any(|o| o.1 == Read::Member(at)),
            })
    }
    /// A matching selected name is insufficient when a loose source changes
    /// between frontend loading and the patch's stable reads.
    pub fn refresh_guid(&self, state: &mut State) {
        if let Some(imports) = &mut state.guid_imports
            && bald_pe_guid::codec::refresh(imports, &self.imports)
        {
            state.guid_imports_updated = true;
        }
    }
    pub fn objects_match(&self, state: &State, found: &[(usize, &[u8])]) -> bool {
        if has_order(state) {
            ordered_indices(state).is_some_and(|indices| {
                objects_match(
                    &self.objects,
                    indices.into_iter().map(|i| {
                        let object = &state.objects[i];
                        (i, object.name.as_str(), object.digest)
                    }),
                    found,
                )
            })
        } else {
            objects_match(
                &self.objects,
                state.objects.iter().enumerate().map(|(i, o)| (i, o.name.as_str(), o.digest)),
                found,
            )
        }
    }
}
/// Whether two reads of an archive agree, hundreds of megabytes compared in parallel.
fn same(par: &bald_par::Par, a: &[u8], b: &[u8]) -> bool {
    use rayon::prelude::*;
    const PIECE: usize = 1 << 20;
    a.len() == b.len() && par.chunks(a, PIECE).zip(par.chunks(b, PIECE)).all(|(a, b)| a == b)
}
fn has_order(state: &State<'_>) -> bool {
    state.roots.as_ref().and_then(|r| r.selection_order.as_ref()).is_some_and(|o| o.owners.is_some())
}
/// The state's objects in selection order. Before a patch removes the codegen
/// units that left their rebuilt archives (`bald_pe_incr_selection_order::begin`
/// drops them from the order), the order has fewer owners than the state has
/// semantic objects: exactly those units, which stand for no selected object.
#[inline(never)]
fn ordered_indices(state: &State<'_>) -> Option<Vec<usize>> {
    let owners = state.roots.as_ref()?.selection_order.as_ref()?.owners.as_deref()?;
    let semantic_count = state.objects.iter().filter(|o| semantic(&o.name)).count();
    if semantic_count != owners.len() {
        let listed: std::collections::BTreeSet<u32> = owners.iter().copied().collect();
        let departing: Vec<&str> = (state.objects.iter().enumerate())
            .filter(|(i, o)| semantic(&o.name) && !listed.contains(&(*i as u32)))
            .map(|(_, o)| o.name.as_str())
            .collect();
        // Slots earlier patches removed stand for no object either.
        let removed = |name: &str| bald_coff_types::SyntheticObject::Removed.is(name);
        if semantic_count != owners.len() + departing.len()
            || departing.iter().any(|name| !name.ends_with(".rcgu.o)") && !removed(name))
        {
            return None;
        }
    }
    let mut selected = 0;
    let indices: Vec<usize> = (0..state.objects.len())
        .filter_map(|i| {
            if !semantic(&state.objects[i].name) {
                return Some(Some(i));
            }
            let index = usize::try_from(*owners.get(selected)?).ok();
            selected += 1;
            Some(index)
        })
        .collect::<Option<_>>()?;
    (selected == owners.len()).then_some(indices)
}
fn names_match<'a>(expected: &[(String, Read)], actual: impl Iterator<Item = &'a str>) -> bool {
    actual.filter(|name| selectable(name)).eq(expected.iter().map(|o| o.0.as_str()))
}
/// What the frontend's selection can contain.
fn selectable(name: &str) -> bool {
    semantic(name) && !linker_made(name)
}
fn objects_match<'a>(
    expected: &[(String, Read)],
    actual: impl Iterator<Item = (usize, &'a str, [u8; 16])>,
    found: &[(usize, &[u8])],
) -> bool {
    let changes: BTreeMap<_, _> = found.iter().copied().collect();
    let mut expected = expected.iter();
    for (index, name, old) in actual.filter(|(_, name, _)| selectable(name)) {
        let Some((selected, read)) = expected.next() else {
            return false;
        };
        let hash = match *read {
            Read::Recorded => old,
            Read::Digest(hash) => hash,
            // The patch read the same archive bytes: its verdict stands.
            Read::Member(_) if name == selected => continue,
            Read::Member(_) => return false,
        };
        if name != selected
            || changes.get(&index).map_or(Some(old), |bytes| bald_pe_write_plan::coff_bytes_digest(bytes)) != Some(hash)
        {
            return false;
        }
    }
    expected.next().is_none()
}
#[cfg(test)]
mod tests {
    use super::{Read, Selected, names_match, objects_match};
    use bald_binary_read::endian::{ByteOrder, Le};
    fn data(value: u8) -> Vec<u8> {
        let mut bytes = vec![0; 20];
        Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
        bytes.push(value);
        bytes
    }
    #[test]
    fn selected_membership_and_load_order_are_both_required() {
        let expected = vec![("one".into(), Read::Digest([1; 16])), ("two".into(), Read::Digest([2; 16]))];
        assert!(names_match(&expected, ["one", "<auto-import>", "two", "<incremental>"].into_iter()));
        for actual in [vec!["two", "one"], vec!["one"], vec!["one", "two", "extra"], vec!["one", "one"]] {
            assert!(!names_match(&expected, actual.into_iter()));
        }
        // The linker makes its resource object after selection.
        assert!(names_match(&expected, ["one", "two", "<resources>"].into_iter()));
    }
    #[test]
    fn selected_bytes_must_match_current_patch_reads() {
        let a = data(1);
        let b = data(2);
        let old = bald_pe_write_plan::coff_bytes_digest(&a).unwrap();
        let new = bald_pe_write_plan::coff_bytes_digest(&b).unwrap();
        let expected = vec![("one".into(), Read::Digest(new))];
        assert!(objects_match(&expected, [(3, "one", old)].into_iter(), &[(3, &b)]));
        assert!(!objects_match(&expected, [(3, "one", old)].into_iter(), &[(3, &a)]));
        assert!(!objects_match(&expected, [(3, "one", old)].into_iter(), &[]));
        assert!(!objects_match(&expected, [(3, "one", old)].into_iter(), &[(3, &[])]));
        assert!(!objects_match(&expected, [(3, "one", new), (4, "extra", old)].into_iter(), &[]));
        assert!(!objects_match(&expected, std::iter::empty(), &[]));
        // From a file the cache proves unchanged, the frontend read what the
        // state recorded: the patch must not have found it changed.
        let unchanged = vec![("one".into(), Read::Recorded)];
        assert!(objects_match(&unchanged, [(3, "one", old)].into_iter(), &[]));
        assert!(!objects_match(&unchanged, [(3, "one", old)].into_iter(), &[(3, &b)]));
    }
    #[test]
    fn capture_uses_semantic_coff_bytes_and_exact_archive_bytes() {
        let data = data(7);
        let object = bald_coff::CoffObject::parse("one", &data).unwrap();
        let archive = b"!<arch>\n";
        let captured = bald_test_support_par::par(|par| {
            Selected::capture(par, std::slice::from_ref(&object), &["members.lib".into()], &[archive], &[], &|_| false)
        });
        assert_eq!(
            captured.objects,
            vec![("one".into(), Read::Digest(bald_pe_write_plan::coff_bytes_digest(&data).unwrap()))]
        );
        assert_eq!(captured.archives, vec![("members.lib".into(), &archive[..])]);
        // A loose object whose file kept its recorded identity is not hashed.
        let captured = bald_test_support_par::par(|par| {
            Selected::capture(par, &[object], &["one".into()], &[&data], &[], &|path| {
                path == std::path::Path::new("one")
            })
        });
        assert_eq!(captured.objects, vec![("one".into(), Read::Recorded)]);
    }
    #[test]
    fn large_archive_members_are_bound_through_their_archive() {
        let data = data(7);
        let object = bald_coff::CoffObject::parse("big.lib(one)", &data).unwrap();
        let mut archive = b"!<arch>\n".to_vec();
        archive.resize(4 << 20, b'\n');
        let captured = bald_test_support_par::par(|par| {
            Selected::capture(par, std::slice::from_ref(&object), &["big.lib".into()], &[&archive], &[], &|_| false)
        });
        assert_eq!(captured.objects, vec![("big.lib(one)".into(), Read::Member(0))]);
        // The patch's verdict on the member stands, whatever its bytes.
        let old = bald_pe_write_plan::coff_bytes_digest(&data).unwrap();
        let members = vec![("big.lib(one)".into(), Read::Member(0))];
        assert!(objects_match(&members, [(3, "big.lib(one)", old)].into_iter(), &[]));
        assert!(objects_match(&members, [(3, "big.lib(one)", old)].into_iter(), &[(3, &data)]));
        assert!(!objects_match(&members, [(3, "big.lib(two)", old)].into_iter(), &[]));
        // A small archive's members are hashed.
        let captured = bald_test_support_par::par(|par| {
            Selected::capture(par, &[object], &["big.lib".into()], &[b"!<arch>\n"], &[], &|_| false)
        });
        assert!(matches!(captured.objects[0].1, Read::Digest(_)));
    }
}

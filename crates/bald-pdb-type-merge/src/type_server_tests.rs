#[cfg(test)]
mod tests {
    use crate::type_server::{Dependency, Resolutions, Server};
    use crate::types;
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_codeview_types::{FIRST, Space, u16_at, u32_at};
    use bald_pdb_model::Module;

    fn record(kind: u16, payload: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0; 4];
        Le::put_at::<u16>(&mut bytes, 2, kind);
        bytes.extend_from_slice(payload);
        for n in (1..=(4 - bytes.len() % 4) % 4).rev() {
            bytes.push(0xf0 + n as u8);
        }
        let length = (bytes.len() - 2) as u16;
        Le::put_at::<u16>(&mut bytes, 0, length);
        bytes
    }

    fn fixture() -> Vec<u8> {
        let mut pointer = 0x74u32.to_le_bytes().to_vec();
        pointer.extend_from_slice(&0x1000cu32.to_le_bytes());
        let types = type_stream(&[record(0x1002, &pointer)], 5);
        let mut function = 0u32.to_le_bytes().to_vec();
        function.extend_from_slice(&FIRST.to_le_bytes());
        function.extend_from_slice(b"function\0");
        let ids = type_stream(&[record(0x1601, &function)], 6);
        let mut info = bald_pdb_model::info_stream([0xab; 16], &[]).unwrap();
        Le::put_at::<u32>(&mut info, 8, 7);
        bald_test_support_par::par(|par| bald_pdb_msf_file::write::build_msf(par, &[vec![], info, types, vec![], ids]))
            .unwrap()
    }

    fn type_stream(records: &[Vec<u8>], hash: u16) -> Vec<u8> {
        let mut packed = bald_codeview_types::Records::default();
        for record in records {
            packed.push(record).unwrap();
        }
        bald_test_support_par::par(|par| bald_codeview_type_stream::stream(par, packed, hash)).unwrap().0
    }

    fn dependency(name: &str, age: u32) -> Vec<u8> {
        let mut payload = vec![0xab; 16];
        payload.extend_from_slice(&age.to_le_bytes());
        payload.extend_from_slice(name.as_bytes());
        payload.push(0);
        let mut out = 4u32.to_le_bytes().to_vec();
        out.extend(record(0x1515, &payload));
        out
    }

    fn module(name: String, types: &[u8]) -> Module<'_> {
        Module { name, types, ..Module::default() }
    }

    #[test]
    fn type_server_maps_are_separate_shared_and_resolved_beside_archive() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("compiler.pdb"), fixture()).unwrap();
        let a = dependency(r"Q:\old-build\compiler.pdb", 3);
        let b = dependency(r"Q:\old-build\compiler.pdb", 7);
        let name = format!("{}(member at 0x40)", dir.path().join("input.lib").display());
        let modules = [module(name.clone(), &a), module(name, &b)];
        let merged = types::merge(&modules, None).unwrap();
        assert!(std::sync::Arc::ptr_eq(merged.maps[0].records.own(), merged.maps[1].records.own()));
        assert_eq!(merged.types.len(), 1);
        assert_eq!(merged.ids.len(), 1);
        assert_eq!(merged.maps[0].remap(FIRST, Space::Type).unwrap(), FIRST);
        assert_eq!(merged.maps[0].remap(FIRST, Space::Id).unwrap(), FIRST);
        assert!(merged.maps[0].remap(FIRST + 1, Space::Type).is_err());
        assert!(merged.maps[0].remap(FIRST + 1, Space::Id).is_err());
        // Revalidation is required even when another module cached this PDB.
        let future = dependency(r"Q:\old-build\compiler.pdb", 8);
        let bad = [module(modules[0].name.clone(), &a), module(modules[0].name.clone(), &future)];
        // A PDB that does not match leaves its module without types (lld-link's
        // LNK4099), and the reason.
        let merged = types::merge(&bad, None).unwrap();
        assert_eq!(merged.unusable.len(), 1);
        assert_eq!(merged.unusable[0].0, 1);
        assert!(merged.unusable[0].1.contains("age"));
        assert!(merged.maps[1].remap(FIRST, Space::Type).is_err());
        assert_eq!(merged.maps[0].remap(FIRST, Space::Type).unwrap(), FIRST);
        let wrong = Dependency { guid: [0xcd; 16], age: 1, name: "compiler.pdb" };
        assert!(wrong.validate([0xab; 16], 7).is_err());
        let no_parent = module("missing/input.obj".into(), &a);
        assert!(types::merge(&[no_parent], Some(dir.path())).is_ok());
    }

    /// Every module is held to the compiler PDB it names, in any order, and
    /// one that is refused leaves nothing of the PDB in the output.
    #[test]
    fn modules_that_do_not_match_a_compiler_pdb_are_each_refused() {
        let dir = tempfile::tempdir().unwrap();
        let (good, damaged) = (dir.path().join("good.pdb"), dir.path().join("damaged.pdb"));
        std::fs::write(&good, fixture()).unwrap();
        std::fs::write(&damaged, &fixture()[..5000]).unwrap();
        let (good, damaged) = (good.to_str().unwrap(), damaged.to_str().unwrap());
        let mut other = dependency(good, 7);
        other[8] ^= 1;
        let kinds = [dependency(good, 7), dependency(good, 8), other, dependency(damaged, 7)];
        for order in [&[1usize, 0, 2][..], &[0, 1, 2, 0], &[2, 1], &[3, 1, 3, 0, 3], &[2, 0, 3, 1, 0]] {
            let modules: Vec<_> = order.iter().map(|&kind| module("a.obj".into(), &kinds[kind])).collect();
            let merged = types::merge(&modules, None).unwrap();
            let refused: Vec<_> = (0..order.len()).filter(|&at| order[at] != 0).collect();
            assert_eq!(merged.unusable.iter().map(|&(at, _)| at).collect::<Vec<_>>(), refused, "{order:?}");
            for (at, why) in &merged.unusable {
                assert_eq!(why, &types::merge(&modules[*at..=*at], None).unwrap().unusable[0].1);
            }
            assert_eq!(merged.types.len(), usize::from(order.contains(&0)));
            assert_eq!(merged.ids.len(), merged.types.len());
        }
    }

    /// Far too slow if each refused module reads and merges the PDB.
    #[test]
    fn many_modules_can_be_refused_by_one_large_compiler_pdb() {
        let mut state = 0x74u32;
        let types: Vec<_> = (0..200_000)
            .map(|_| {
                state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
                record(
                    0x1201,
                    &[1u32.to_le_bytes(), 0x74u32.to_le_bytes(), (state % 0x1000).to_le_bytes()].concat()[..12],
                )
            })
            .collect();
        let info = bald_pdb_model::info_stream([0xab; 16], &[]).unwrap();
        let streams = [vec![], info, type_stream(&types, 5), vec![], type_stream(&[], 6)];
        let bytes = bald_test_support_par::par(|par| bald_pdb_msf_file::write::build_msf(par, &streams)).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("large.pdb");
        std::fs::write(&path, bytes).unwrap();
        let mut other = dependency(path.to_str().unwrap(), 0);
        other[8] ^= 1;
        let modules: Vec<_> = (0..20_000).map(|_| module("a.obj".into(), &other)).collect();
        let merged = types::merge(&modules, None).unwrap();
        assert_eq!((merged.unusable.len(), merged.types.len()), (modules.len(), 0));
    }

    #[test]
    fn resolutions_probe_each_candidate_path_once() {
        let dir = tempfile::tempdir().unwrap();
        let pdb = dir.path().join("compiler.pdb");
        std::fs::write(&pdb, fixture()).unwrap();
        let recorded = pdb.to_str().unwrap();
        let dependency = Dependency { guid: [0xab; 16], age: 1, name: recorded };
        let mut resolutions = Resolutions::default();
        let first = dir.path().join("a").join("first.obj");
        assert_eq!(resolutions.resolve(&dependency, first.to_str().unwrap(), None, &[]).unwrap(), pdb);
        // Every later object finds the recorded path from the first probe.
        std::fs::remove_file(&pdb).unwrap();
        let second = dir.path().join("b").join("second.obj");
        assert_eq!(resolutions.resolve(&dependency, second.to_str().unwrap(), None, &[]).unwrap(), pdb);
        assert!(Resolutions::default().resolve(&dependency, second.to_str().unwrap(), None, &[]).is_err());
        // A command-line PDB of the same GUID still comes first.
        let named = [([0xab; 16], dir.path().join("named.pdb"))];
        assert_eq!(resolutions.resolve(&dependency, second.to_str().unwrap(), None, &named).unwrap(), named[0].1);
    }

    #[test]
    fn rejects_truncated_msf_and_bad_stream_indices_without_panics() {
        let bytes = fixture();
        for end in [0, 31, 32, 55, 56, 4095, bytes.len() - 1] {
            assert!(bald_test_support_par::par(|par| Server::read(par, &bytes[..end])).is_err(), "length {end}");
        }
        for (at, value) in [(32, 0), (40, u32::MAX), (44, u32::MAX), (52, u32::MAX), (3 * 4096, u32::MAX)] {
            let mut bad = bytes.clone();
            Le::put_at::<u32>(&mut bad, at, value);
            assert!(bald_test_support_par::par(|par| Server::read(par, &bad)).is_err(), "offset {at}");
        }
        let dep = dependency("compiler.pdb", 3);
        for end in 8..dep.len() - 1 {
            assert!(Dependency::parse(&dep[..end]).is_err(), "length {end}");
        }
    }

    #[test]
    fn converts_module_source_names_into_item_dependencies() {
        let mut streams = vec![
            vec![],
            bald_pdb_model::info_stream([1; 16], &[("/names".into(), 5)]).unwrap(),
            type_stream(&[], 6),
            vec![],
            vec![],
        ];
        let mut source = FIRST.to_le_bytes().to_vec();
        source.extend_from_slice(&1u32.to_le_bytes());
        source.extend_from_slice(&42u32.to_le_bytes());
        source.extend_from_slice(&3u16.to_le_bytes());
        streams[4] = type_stream(&[record(0x1607, &source)], 7);
        let mut names = vec![0; 12];
        Le::put_at::<u32>(&mut names, 0, 0xeffeeffe);
        Le::put_at::<u32>(&mut names, 4, 1);
        let strings = b"\0source.cpp\0";
        Le::put_at::<u32>(&mut names, 8, strings.len() as u32);
        names.extend_from_slice(strings);
        streams.push(names);
        let server = bald_test_support_par::par(|par| {
            Server::read(par, &bald_pdb_msf_file::write::build_msf(par, &streams).unwrap())
        })
        .unwrap();
        assert_eq!(u16_at(&server.ids[0], 2).unwrap(), 0x1606);
        assert_eq!(u32_at(&server.ids[0], 8).unwrap(), FIRST + 1);
        assert_eq!(u32_at(&server.ids[0], 12).unwrap(), 42);
        assert_eq!(&server.ids[1][8..19], b"source.cpp\0");
    }
}

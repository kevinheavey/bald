// Exercise the public ordering pass and export its actual inverse permutation to Lean.
use bald_elf_hash::{elf_hash, gnu_hash};
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_gnu_order::{DynsymTables, order};
use bald_layout_types::{CopyAlias, CopyRelocationId, DynStringOffset, DynamicSymbolHash, DynsymMap};
use bald_par::Par;

fn name(i: usize) -> [u8; 3] {
    [255, (i % 13 + 1) as u8, (i % 31 + 1) as u8]
}

fn check(par: &Par, n: usize, alias_count: usize, cached: bool, dense: bool) {
    let globals = 2 + n - alias_count;
    let mut ids = vec![];
    let mut offsets = vec![];
    let mut hashes = vec![];
    let mut map = DynsymMap::default();
    if dense {
        map.make_dense(globals);
    }
    let mut aliases = vec![];
    let mut strings = vec![0];
    let mut versions: Vec<_> = (0..n + 3).map(|i| i as u16).collect();
    for i in 0..n + 2 {
        let offset = DynStringOffset::from_usize_unchecked(strings.len());
        strings.extend(name(i));
        strings.push(0);
        if cached {
            hashes.push(DynamicSymbolHash::from((elf_hash(&name(i)), gnu_hash(&name(i)))));
        }
        if i < globals {
            let global = GlobalId::from_usize_unchecked(i);
            ids.push(global);
            offsets.push(offset);
            map.insert(global, DynamicSymbolId::from_usize_unchecked(i + 1));
        } else {
            aliases.push(CopyAlias {
                name: offset,
                copy: CopyRelocationId::from_usize_unchecked(i - globals),
                index: DynamicSymbolId::from_u32(0),
                sym_type: 1,
                weak: i % 2 != 0,
                copy_record: false,
                size: i as u64,
            });
        }
    }
    order(
        par,
        DynsymTables {
            dynstr: &strings,
            dynsyms: &mut ids,
            name_offsets: &mut offsets,
            hashes: &mut hashes,
            map: &mut map,
            aliases: &mut aliases,
            versym: &mut versions,
            symoffset: DynamicSymbolId::from_u32(3),
        },
        true,
        true,
    );

    let mut expected: Vec<_> = (0..n + 2).collect();
    expected[2..].sort_by_key(|&i| gnu_hash(&name(i)) % (n / 4).max(1) as u32);
    let (mut gi, mut ai) = (0, 0);
    assert_eq!(versions[0], 0);
    assert_eq!(versions.len(), n + 3);
    assert_eq!(hashes.len(), if cached || n >= 8 { n + 2 } else { 0 });
    for (k, i) in expected.into_iter().enumerate() {
        assert_eq!(versions[k + 1] as usize, i + 1);
        if !hashes.is_empty() {
            assert_eq!(hashes[k].gnu, gnu_hash(&name(i)));
            assert_eq!(hashes[k].elf, elf_hash(&name(i)));
        }
        if i < globals {
            assert_eq!(ids[gi].index(), i);
            assert_eq!(map.index(ids[gi]).index(), k + 1);
            assert_eq!(offsets[gi].index(), 1 + 4 * i);
            gi += 1;
        } else {
            let a = &aliases[ai];
            assert_eq!(a.index.index(), k + 1);
            assert_eq!(a.name.index(), 1 + 4 * i);
            assert_eq!(a.copy.index(), i - globals);
            assert_eq!(a.weak, i % 2 != 0);
            assert_eq!(a.size, i as u64);
            ai += 1;
        }
    }
    assert_eq!((gi, ai), (ids.len(), aliases.len()));
    if n <= 1031 && !cached && dense {
        print!("{n} {alias_count}");
        for v in &versions[1..] {
            print!(" {}", v - 1);
        }
        println!();
    }
}

fn main() {
    Par::enter(|par| {
        for n in [0, 1, 7, 8, 9, 32, 65, 1024, 1031, 16383, 16384, 16385, 32771] {
            for aliases in [0, n / 3, n] {
                for cached in [false, true] {
                    for dense in [false, true] {
                        check(par, n, aliases, cached, dense);
                    }
                }
            }
        }
    });
}

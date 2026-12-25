//! Exercise the production mapped store and provisional image together.
use bald_elf_replace_again::ProvisionalImage;
use bald_elf_replace_elf::Writes;
use bald_elf_replace_state::{State, UNPUBLISHED};
use bald_output_io::OutputTransaction;
use bald_par::Par;
use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};

fn trial(par: &Par, dir: &Path, direct: bool, parallel: bool, required: bool, block: u8, len: usize) {
    fs::create_dir(dir).unwrap();
    let bin = dir.join("bin");
    fs::create_dir(&bin).unwrap();
    let path = bin.join("out");
    let cache = dir.join("cache");
    let tmp = dir.join("cache.elf-replace.tmp");
    let saved = dir.join("cache.elf-replace");
    match block {
        1 => fs::create_dir(&tmp).unwrap(),
        2 => fs::create_dir(&saved).unwrap(),
        _ => {}
    }
    let seed = OutputTransaction::default();
    bald_output_io::write_fresh_file::<true>(par, &path, &[165; 16], &seed).unwrap();
    seed.commit(par).unwrap();
    let file = fs::OpenOptions::new().read(true).write(true).open(&path).unwrap();
    let ino = file.metadata().unwrap().ino();
    let tx = OutputTransaction::default();
    if block == 3 {
        let sibling = dir.join("sibling");
        bald_output_io::write_fresh_file::<true>(par, &sibling, b"blocked", &tx).unwrap();
        fs::create_dir(sibling).unwrap();
    }
    if direct {
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o500)).unwrap();
    }
    let image = ProvisionalImage::stage(&path, &file, &tx).unwrap();
    let working = tx.resolve(&path).into_owned();
    assert_eq!(working == path, direct);
    assert_eq!(fs::metadata(&working).unwrap().ino(), ino);
    assert_eq!(path.try_exists().unwrap(), direct);
    let mut writes = Writes::default();
    writes.put(1, vec![34; 3]);
    writes.put(2, vec![51; 3]);
    writes.put(6, vec![68; 2]);
    writes.put(12, vec![85; len]);
    let mut state = State::default();
    state.output_size = 16;
    state.selected_members = required.then(|| vec!["lib.a(member.o)".into()]);
    // SAFETY: Each trial owns this staged file exclusively. Its size is
    // fixed and no other mapping or writer exists for its lifetime.
    let mut map = unsafe { memmap2::MmapMut::map_mut(&file).unwrap() };
    let mut copied = None;
    let uncached = bald_input_cache_state::CacheHandles::new(None).commit();
    let result = image.write_and_publish(par, &state, &cache, parallel, uncached, || {
        let result = writes.store_in(par, &mut map);
        copied = Some(result.is_ok());
        assert_eq!(path.try_exists().unwrap(), direct);
        assert_eq!(fs::read(&working).unwrap(), &map[..]);
        result
    });
    let bytes = map.to_vec();
    drop(map);
    let success = result.is_ok();
    let recorded = match result {
        Ok(Some(stamp)) => {
            tx.commit(par).unwrap();
            stamp.revision != UNPUBLISHED.revision
        }
        Ok(None) => panic!("missing publication outcome"),
        Err(_) => {
            tx.rollback().unwrap();
            false
        }
    };
    if direct {
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o700)).unwrap();
    } else {
        assert!(!working.try_exists().unwrap());
    }
    assert!(!tmp.is_file());
    let visible = path.try_exists().unwrap();
    if visible {
        assert_eq!(fs::read(&path).unwrap(), bytes);
        assert_eq!(fs::metadata(&path).unwrap().ino(), ino);
    }
    let bits = [copied.unwrap(), success, recorded, saved.is_file(), visible];
    let fields = bits.map(|v| u8::from(v).to_string()).join(" ");
    let payload = bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
    println!("{} {} {} {block} {len} {fields} {payload}", u8::from(direct), u8::from(parallel), u8::from(required));
}

fn main() {
    let base = PathBuf::from(std::env::args_os().nth(1).unwrap());
    // Privileged users may bypass directory permissions.
    let test = base.join("mode");
    fs::create_dir(&test).unwrap();
    fs::set_permissions(&test, fs::Permissions::from_mode(0o500)).unwrap();
    let blocked = match fs::File::create(test.join("test")) {
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => true,
        Err(e) => panic!("{e}"),
        Ok(_) => false,
    };
    fs::set_permissions(&test, fs::Permissions::from_mode(0o700)).unwrap();
    println!("permissions {}", u8::from(blocked));
    Par::enter(move |par| {
        let mut i = 0;
        for direct in [false, true] {
            if direct && !blocked {
                continue;
            }
            for parallel in [false, true] {
                for required in [false, true] {
                    for block in 0..4 {
                        for len in 0..=8 {
                            trial(par, &base.join(format!("map-{i}")), direct, parallel, required, block, len);
                            i += 1;
                        }
                    }
                }
            }
        }
    });
}

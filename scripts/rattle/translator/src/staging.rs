//! Keep Bazel's generated packages and output links outside the compiler checkout.
use anyhow::{Result, ensure};
use std::{
    env, fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
};

fn link(source: &Path, dest: &Path) -> Result<()> {
    if let Ok(existing) = fs::read_link(dest) {
        ensure!(existing == source, "stale staging link {}", dest.display());
    } else {
        symlink(source, dest)?;
    }
    Ok(())
}

pub fn workspace() -> Result<(PathBuf, PathBuf)> {
    if let Some(configured) = env::var_os("RATTLE_ROOT") {
        let root = PathBuf::from(configured).canonicalize()?;
        return Ok((root.clone(), root));
    }
    let tools = PathBuf::from(env::var_os("RATTLE_TOOLCHAIN").unwrap_or_else(|| "/workspace/rattle/rattle".into()))
        .canonicalize()?;
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/isolated");
    let root = base.join("rattle");
    fs::create_dir_all(&root)?;
    for name in ["antt", "bazel", "build", "compiler", "library", "logic", "reference", "third_party", "tools"] {
        link(&tools.join(name), &root.join(name))?;
    }
    for name in ["antt", "x86-model"] {
        link(&tools.parent().unwrap().join(name), &base.join(name))?;
    }
    for name in
        [".bazelrc", ".bazelversion", "BUILD.bazel", "MODULE.bazel", "MODULE.bazel.lock", "REPO.bazel", "user.bazelrc"]
    {
        let src = tools.join(name);
        let dst = root.join(name);
        if name == "user.bazelrc" && !src.exists() {
            ensure!(!dst.exists(), "stale user.bazelrc in {}", root.display());
            continue;
        }
        if dst.exists() {
            ensure!(
                fs::read(&src)? == fs::read(&dst)?,
                "staged {name} differs from compiler checkout in {}",
                root.display()
            );
        } else {
            let mut tmp = tempfile::NamedTempFile::new_in(&root)?;
            std::io::copy(&mut fs::File::open(src)?, &mut tmp)?;
            tmp.persist_noclobber(dst)?;
        }
    }
    Ok((root, tools))
}

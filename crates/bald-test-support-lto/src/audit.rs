//! The matched compiler, runtime and helper used by LLVM API regression tests.
use crate::{helper::native_helper, llvm_config_program, llvm_toolchain};
use std::path::{Path, PathBuf};

pub struct Toolchain {
    pub library: PathBuf,
    pub helper: PathBuf,
    pub clang: PathBuf,
}

impl Toolchain {
    /// Use the ordinary native-LTO test lane instead of requiring manual setup.
    /// Explicit overrides remain strict; the validation gate requires the SDK.
    pub fn discover() -> Option<Self> {
        let library = std::env::var_os("BALD_TEST_LTO_LIBRARY").map(PathBuf::from);
        let (bin, library) = if let Some(library) = library {
            (library.parent().unwrap().join("../bin"), library)
        } else if llvm_config_program().is_some() {
            llvm_toolchain()
        } else {
            assert!(
                std::env::var_os("BALD_REQUIRE_NATIVE_LTO").is_none(),
                "LLVM API tests require an LLVM SDK; set LLVM_CONFIG"
            );
            eprintln!("skipping: LLVM API tests require an LLVM SDK; set LLVM_CONFIG");
            return None;
        };
        let clang = std::env::var_os("BALD_TEST_CLANG")
            .map(PathBuf::from)
            .unwrap_or_else(|| bin.join(format!("clang{}", std::env::consts::EXE_SUFFIX)));
        assert!(library.is_file(), "missing libLTO: {}", library.display());
        assert!(clang.is_file(), "missing Clang: {}", clang.display());
        let executable = std::env::current_exe().unwrap();
        let helper = native_helper(&helper_directory(&executable).join("bald"))?;
        Some(Self { library, helper, clang })
    }
}

/// Use one helper and build lock per Cargo profile, including when Cargo puts
/// each test executable in its own `build/<package>/<hash>/out` directory.
fn helper_directory(executable: &Path) -> &Path {
    let directory = executable.parent().unwrap();
    if directory.ends_with("deps") {
        return directory.parent().unwrap();
    }
    if directory.ends_with("out")
        && let Some(build) = directory.ancestors().nth(3)
        && build.ends_with("build")
        && let Some(profile) = build.parent()
    {
        return profile;
    }
    directory
}

#[cfg(test)]
mod tests {
    use super::helper_directory;
    use std::path::Path;

    #[test]
    fn audit_tests_share_the_cargo_profile_helper() {
        let profile = Path::new("target/ci-test");
        for test in ["deps/metadata-hash", "build/pkg/first/out/metadata-hash", "build/other/second/out/discovery-hash"]
        {
            assert_eq!(helper_directory(&profile.join(test)), profile);
        }
        assert_eq!(helper_directory(Path::new("custom/out/test")), Path::new("custom/out"));
    }
}

//! Known compiler builds for the private MSVC symbol and code generation interfaces.
pub fn host_x64(version: [u16; 4], machine: u16) -> bool {
    let [major, minor, build, revision] = version;
    if major != 19 {
        return false;
    }
    if !matches!(machine, 0x8664 | 0x14c | 0xaa64) {
        return false;
    }
    matches!(
        (minor, build, revision),
        (29, 30159, 0)
            | (30, 30715, 0)
            | (31, 31107, 0)
            | (32, 31342, 0)
            | (33, 31631, 0)
            | (34, 31948, 0)
            | (35, 32217, 1)
            | (36, 32548, 0)
            | (37, 32826, 1)
            | (38, 33145, 0)
            | (39, 33523, 0)
            | (40, 33821, 0)
            | (41, 34123, 0)
            | (42, 34444, 0)
            | (43, 34810, 0)
            | (44, 35217 | 35230, 0)
            | (50, 35741, 0)
            | (51, 36263, 0)
            | (52, 37032, 0)
            | (53, 37101, 0)
    )
}

/// Hostarm64 uses its own compiler binaries. A matching Hostx64
/// version number alone says nothing about this interface.
pub fn host_arm64(version: [u16; 4], machine: u16) -> bool {
    machine == 0xaa64 && matches!(version, [19, 44, 35230, 0] | [19, 52, 37032, 0])
}

#[cfg(test)]
mod tests {
    use super::{host_arm64, host_x64};

    #[test]
    fn native_arm64_has_its_own_target_and_version_checks() {
        for version in [[19, 44, 35230, 0], [19, 52, 37032, 0]] {
            assert!(host_arm64(version, 0xaa64));
            assert!(!host_arm64(version, 0x8664));
            assert!(!host_arm64(version, 0x14c));
        }
        assert!(!host_arm64([19, 44, 35217, 0], 0xaa64));
        assert!(!host_arm64([19, 52, 37032, 1], 0xaa64));
    }

    #[test]
    fn match_the_full_patch_and_target() {
        for machine in [0x14c, 0x8664, 0xaa64] {
            assert!(host_x64([19, 35, 32217, 1], machine));
            assert!(!host_x64([19, 35, 32217, 0], machine));
            assert!(host_x64([19, 44, 35230, 0], machine));
            assert!(!host_x64([19, 44, 35231, 0], machine));
            assert!(!host_x64([20, 44, 35230, 0], machine));
        }
        assert!(!host_x64([19, 44, 35230, 0], 0x1c4));
    }
}

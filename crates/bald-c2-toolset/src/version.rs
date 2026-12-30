//! Known compiler builds for the private MSVC symbol and code generation interfaces.
pub fn host_x64(version: [u16; 4], machine: u16) -> bool {
    if machine == 0xa641 {
        // The archived Hostx64 ARM64 compilers through 19.43 also
        // passed the ARM64EC matrix. Later patches have separate pins.
        return host_arm64(version, machine) || ((29..=43).contains(&version[1]) && host_x64(version, 0xaa64));
    }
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
    match machine {
        0x14c => version == [19, 52, 37032, 0],
        0x8664 if matches!(version, [19, 42, 34444, 0] | [19, 43, 34810, 0]) => true,
        0xaa64 | 0xa641 | 0x8664 => matches!(version, [19, 44, 35230, 0] | [19, 52, 37032, 0]),
        _ => false,
    }
}

/// Built-in versions run directly. An unlisted patch is eligible only
/// for the companion restricted to this exact host, target and version.
/// Keep the original Hostx64/x64 file name and compile-time pin.
#[cfg(any(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")), test))]
pub(crate) fn verify(version: [u16; 4], machine: u16, arm_host: bool, pin: Option<&str>) -> anyhow::Result<()> {
    let [a, b, c, d] = version;
    let platform = match (arm_host, machine) {
        (false, 0x8664) => "x64",
        (false, 0x14c) => "x86",
        (false, 0xaa64) => "arm64",
        (true, 0xaa64) => "arm64-native",
        (true, 0x8664) => "arm64-x64",
        (true, 0x14c) => "arm64-x86",
        (false, 0xa641) => "arm64ec",
        (true, 0xa641) => "arm64ec-native",
        _ => anyhow::bail!("unsupported /GL host and target"),
    };
    anyhow::ensure!(a == 19 && b >= 29, "unsupported MSVC c2.dll {a}.{b}.{c}.{d} for machine 0x{machine:04x}");
    let supported = match pin {
        Some(name) if platform == "x64" => name == format!("{a}.{b}.{c}.{d}"),
        Some(name) => name == format!("{platform}-{a}.{b}.{c}.{d}"),
        None if arm_host => host_arm64(version, machine),
        None => host_x64(version, machine),
    };
    if !supported {
        return Err(crate::UnknownPatch { platform, version }.into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{host_arm64, host_x64, verify};

    #[test]
    fn patch_helpers_are_specific_to_the_host_target_and_revision() {
        let version = [19, 44, 35230, 2];
        let cases = [
            (false, 0x8664, "x64", "19.44.35230.2"),
            (false, 0x14c, "x86", "x86-19.44.35230.2"),
            (false, 0xaa64, "arm64", "arm64-19.44.35230.2"),
            (true, 0xaa64, "arm64-native", "arm64-native-19.44.35230.2"),
            (false, 0xa641, "arm64ec", "arm64ec-19.44.35230.2"),
            (true, 0xa641, "arm64ec-native", "arm64ec-native-19.44.35230.2"),
        ];
        for (arm, target, platform, pin) in cases {
            let err = verify(version, target, arm, None).unwrap_err();
            let patch = err.downcast_ref::<crate::UnknownPatch>().unwrap();
            assert_eq!(patch.companion_name(), format!("bald-c2-bc26-{platform}-19.44.35230.2.exe"));
            for (_, _, _, candidate) in cases {
                assert_eq!(verify(version, target, arm, Some(candidate)).is_ok(), pin == candidate);
            }
            // A validation build must not accept even a built-in patch in place of its pin.
            assert!(verify([19, 44, 35230, 0], target, arm, Some(pin)).is_err());
            assert!(verify([19, 44, 35230, 0], target, arm, None).is_ok());
        }
        for error in [
            verify([19, 16, 27054, 0], 0x8664, false, Some("19.16.27054.0")),
            verify([20, 44, 35230, 2], 0x8664, false, None),
            verify(version, 0x1c4, true, None),
        ] {
            assert!(!error.unwrap_err().is::<crate::UnknownPatch>());
        }
    }

    #[test]
    fn native_arm64_has_its_own_target_and_version_checks() {
        for version in [[19, 44, 35230, 0], [19, 52, 37032, 0]] {
            assert!(host_arm64(version, 0xaa64));
            assert!(host_arm64(version, 0xa641));
            assert!(host_x64(version, 0xa641));
            assert!(host_arm64(version, 0x8664));
            assert_eq!(host_arm64(version, 0x14c), version[1] == 52);
        }
        assert!(host_arm64([19, 42, 34444, 0], 0x8664));
        for machine in [0x14c, 0xaa64, 0xa641] {
            assert!(!host_arm64([19, 42, 34444, 0], machine));
        }
        assert!(!host_arm64([19, 42, 34444, 1], 0x8664));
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
        assert!(host_x64([19, 40, 33821, 0], 0xa641));
        assert!(!host_arm64([19, 40, 33821, 0], 0xa641));
        assert!(!host_x64([19, 40, 33821, 1], 0xa641));
        assert!(!host_x64([19, 44, 35230, 0], 0x1c4));
    }
}

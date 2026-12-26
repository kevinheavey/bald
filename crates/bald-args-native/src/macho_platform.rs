//! The target of a Mach-O link that names none: its first object's.

use bald_args_common::InputKind;
use bald_args_state::ParseState;
use std::io::Read;
use std::path::Path;

/// Commands past this are not a compiler's; such a file states no platform here.
const MAX_COMMANDS: u32 = 1 << 24;

/// As Apple's ld does, take the platform, minimum system and SDK of the first
/// object on the command line that states them. Projects that call `ld`
/// themselves (Redis's test modules) pass no `-platform_version`.
#[cold]
pub fn infer(state: &mut ParseState<'_>) -> anyhow::Result<()> {
    let version = state.input.inputs.iter().filter(|input| !input.binary).find_map(|input| {
        #[expect(clippy::wildcard_enum_match_arm, reason = "only named files can be objects")]
        let path = match &input.kind {
            InputKind::File(path) => Path::new(path.as_ref()),
            InputKind::NativeFile(path) => path,
            _ => return None,
        };
        object_version(path)
    });
    if let Some(version) = version {
        state.macho.set_platform_version(version)?;
        // The options alone do not say what the link targets.
        let (platform, minimum, sdk) = version;
        state.common.aux_hash ^=
            (u64::from(platform) << 32 | u64::from(minimum)).rotate_left(17) ^ u64::from(sdk).rotate_left(47);
    }
    Ok(())
}

fn object_version(path: &Path) -> Option<(u32, u32, u32)> {
    // Opening a FIFO here would take its bytes from the input's own read.
    let mut file = path.is_file().then(|| std::fs::File::open(path).ok()).flatten()?;
    let mut data = vec![0; 32];
    file.read_exact(&mut data).ok()?;
    let little = [[0xcf, 0xfa, 0xed, 0xfe], [0xce, 0xfa, 0xed, 0xfe]].iter().any(|magic| data.starts_with(magic));
    let word = |data: &[u8], at: usize| Some(u32::from_le_bytes(*data.get(at..)?.first_chunk()?));
    // MH_OBJECT, not a dylib or bundle given by path.
    if !little || word(&data, 12)? != 1 {
        return None;
    }
    let size = word(&data, 20).filter(|&size| size <= MAX_COMMANDS)?;
    file.take(u64::from(size)).read_to_end(&mut data).ok()?;
    let header = bald_macho_read::read_header(&data).ok()?;
    let mut commands = bald_macho_read::command_iter(&data, &header).ok()?;
    commands.find_map(|(_, command, bytes)| {
        let platform = match command.cmd {
            bald_macho_types::LC_BUILD_VERSION => return Some((word(bytes, 8)?, word(bytes, 12)?, word(bytes, 16)?)),
            // LC_VERSION_MIN_MACOSX, _IPHONEOS, _TVOS and _WATCHOS.
            0x24 => 1,
            0x25 => 2,
            0x2f => 3,
            0x30 => 4,
            _ => return None,
        };
        Some((platform, word(bytes, 8)?, word(bytes, 12)?))
    })
}

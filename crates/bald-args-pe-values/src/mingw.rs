use anyhow::{Result, bail};
use bald_args_pe::Subsystem;
use bald_args_spelling::numbers::strtoul;

pub fn address(text: &str, lld: bool) -> Result<u64> {
    if lld {
        return super::number(text);
    }
    match strtoul(text) {
        (Some(value), _) => Ok(value),
        _ => bail!("invalid number: {text}"),
    }
}

pub fn size_pair(text: &str, option: &str, lld: bool) -> Result<(u64, Option<u64>)> {
    if lld {
        return super::size_pair(text);
    }
    let mut fields = text.split(',');
    let reserve_text = fields.next().unwrap_or_default();
    if reserve_text.is_empty() {
        bail!("{option}: missing reserve size");
    }
    let reserve = match strtoul(reserve_text) {
        (Some(value), "") => value,
        _ => bail!("{option}: invalid reserve size `{reserve_text}`"),
    };
    let commit = match fields.next() {
        Some("") => bail!("{option}: missing commit size after comma"),
        Some(value) => {
            Some(address(value, false).map_err(|_| anyhow::anyhow!("{option}: invalid commit size `{value}`"))?)
        }
        None => None,
    };
    Ok((reserve, commit))
}

pub fn version_component(text: &str, option: &str) -> Result<u16> {
    address(text, false)
        .map(|value| value as u16)
        .map_err(|_| anyhow::anyhow!("{option}: invalid version component `{text}`"))
}

pub fn alignment(text: &str, option: &str, lld: bool) -> Result<u32> {
    let value = address(text, lld).map_err(|_| anyhow::anyhow!("{option}: invalid alignment `{text}`"))?;
    let value = u32::try_from(value).map_err(|_| anyhow::anyhow!("{option}: alignment {value} exceeds 32 bits"))?;
    if value == 0 || !value.is_power_of_two() {
        bail!("{option}: alignment must be a nonzero power of two");
    }
    Ok(value)
}

/// The subsystem (`None` to infer it), its major and minor versions, and
/// whether GNU's leftover-text warning applies.
type ParsedSubsystem = (Option<Subsystem>, Option<u16>, Option<u16>, bool);

/// GNU ld's `--subsystem <name|number>[:major[.minor]]`: the subsystem, the version parts given,
/// and whether ld would warn "bad version number". Names are ld's
/// (`native`, `windows`, `console`, `posix`, `wince`, `xbox`); a number
/// below 65536 selects that subsystem; anything else is ld's "invalid
/// subsystem type". Numbers are read as ld reads them, with C's `strtoul`
/// (base 0): `windows:` is major version 0, a minor follows only a `.`, and
/// whatever is left over is the warning.
fn subsystem(text: &str, lld: bool) -> Result<ParsedSubsystem> {
    let (name, version) = match text.split_once(':') {
        Some((name, version)) => (name, Some(version)),
        None => (text, None),
    };
    if lld {
        let value = version.filter(|v| !v.is_empty()).map(super::version_parts).transpose()?;
        let (name, _) = super::subsystem(name)?;
        // `default` leaves the subsystem to be inferred, as lld-link does.
        return Ok((name, value.map(|v| v.0), value.and_then(|v| v.1), false));
    }
    let canonical = match name {
        "native" | "windows" | "console" | "posix" | "wince" | "xbox" => Subsystem::named(name).unwrap(),
        _ => match strtoul(name) {
            (Some(number), "") if number < 0x1_0000 => Subsystem(number as u16),
            _ => bail!("invalid subsystem type {text}"),
        },
    };
    let Some(version) = version else {
        return Ok((Some(canonical), None, None, false));
    };
    // ld stores each part in a 16-bit field.
    let part = |text| {
        let (value, rest) = strtoul(text);
        (value.unwrap_or(0) as u16, rest)
    };
    let (major, rest) = part(version);
    let (minor, rest) = match rest.strip_prefix('.') {
        Some(after) => {
            let (minor, rest) = part(after);
            (Some(minor), rest)
        }
        None => (None, rest),
    };
    Ok((Some(canonical), Some(major), minor, !rest.is_empty()))
}

/// Apply MinGW subsystem policy, retaining versions when none is specified.
pub fn set_subsystem(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    pe: &mut bald_args_pe::PeArgs,
    value: &str,
    lld: bool,
) -> Result<()> {
    let (name, major, minor, bad_version) = subsystem(value, lld)?;
    if bad_version {
        diagnostics.warn(format_args!("bad version number in -subsystem option"));
    }
    pe.subsystem = name;
    name_versions(pe, major, minor, lld);
    Ok(())
}

/// Versions that belong to the winning subsystem name. LLD starts again
/// from 6.0 unless some component has a switch of its own.
fn name_versions(pe: &mut bald_args_pe::PeArgs, major: Option<u16>, minor: Option<u16>, lld: bool) {
    if lld && !pe.header.mingw_version_components {
        pe.header.subsystem_version = (6, 0);
    }
    if let Some(major) = major {
        pe.header.subsystem_version.0 = major;
        pe.header.mingw_subsystem_version.0 = major;
        pe.header.gnu_explicit |= bald_args_pe::explicit::SUBSYSTEM_MAJOR;
    }
    if let Some(minor) = minor {
        pe.header.subsystem_version.1 = minor;
        pe.header.mingw_subsystem_version.1 = minor;
        pe.header.gnu_explicit |= bald_args_pe::explicit::SUBSYSTEM_MINOR;
    }
}
/// The recognized option owns its spelling, destination and forwarding rules.
#[derive(Clone, Copy)]
pub enum VersionComponent {
    OsMajor,
    OsMinor,
    ImageMajor,
    ImageMinor,
    SubsystemMajor,
    SubsystemMinor,
}
impl VersionComponent {
    #[inline]
    pub fn parse(option: &str) -> Option<Self> {
        Some(match option {
            "--major-os-version" => Self::OsMajor,
            "--minor-os-version" => Self::OsMinor,
            "--major-image-version" => Self::ImageMajor,
            "--minor-image-version" => Self::ImageMinor,
            "--major-subsystem-version" => Self::SubsystemMajor,
            "--minor-subsystem-version" => Self::SubsystemMinor,
            _ => return None,
        })
    }

    #[inline]
    pub fn explicit(self) -> u8 {
        use bald_args_pe::explicit;
        match self {
            Self::OsMajor => explicit::OS_MAJOR,
            Self::OsMinor => explicit::OS_MINOR,
            Self::ImageMajor => explicit::IMAGE_MAJOR,
            Self::ImageMinor => explicit::IMAGE_MINOR,
            Self::SubsystemMajor => explicit::SUBSYSTEM_MAJOR,
            Self::SubsystemMinor => explicit::SUBSYSTEM_MINOR,
        }
    }

    fn option(self) -> &'static str {
        match self {
            Self::OsMajor => "--major-os-version",
            Self::OsMinor => "--minor-os-version",
            Self::ImageMajor => "--major-image-version",
            Self::ImageMinor => "--minor-image-version",
            Self::SubsystemMajor => "--major-subsystem-version",
            Self::SubsystemMinor => "--minor-subsystem-version",
        }
    }

    /// MinGW LLD forwards OS/subsystem versions but ignores image versions.
    pub fn apply(self, pe: &mut bald_args_pe::PeArgs, value: &str, lld: bool) -> Result<()> {
        if lld && matches!(self, Self::ImageMajor | Self::ImageMinor) {
            return Ok(());
        }
        let minor = matches!(self, Self::OsMinor | Self::ImageMinor | Self::SubsystemMinor);
        let value = if lld && value.is_empty() && minor {
            0
        } else if lld {
            super::version_component(value)?
        } else {
            version_component(value, self.option())?
        };
        self.set(pe, value, lld);
        Ok(())
    }

    fn set(self, pe: &mut bald_args_pe::PeArgs, value: u16, lld: bool) {
        if lld && !pe.header.mingw_version_components {
            // A later forwarded COFF option can still replace this.
            pe.header.subsystem_version = pe.header.mingw_subsystem_version;
            pe.header.mingw_version_components = true;
        }
        match self {
            Self::OsMajor => pe.header.os_version.0 = value,
            Self::OsMinor => pe.header.os_version.1 = value,
            Self::ImageMajor => pe.header.image_version.0 = value,
            Self::ImageMinor => pe.header.image_version.1 = value,
            Self::SubsystemMajor => {
                pe.header.subsystem_version.0 = value;
                pe.header.mingw_subsystem_version.0 = value;
            }
            Self::SubsystemMinor => {
                pe.header.subsystem_version.1 = value;
                pe.header.mingw_subsystem_version.1 = value;
            }
        }
    }
}
/// Compatibility entry point for callers with a raw option name.
pub fn set_version(pe: &mut bald_args_pe::PeArgs, option: &str, value: &str, lld: bool) -> Result<()> {
    VersionComponent::parse(option)
        .ok_or_else(|| anyhow::anyhow!("unknown version option: {option}"))?
        .apply(pe, value, lld)
}

#[cfg(test)]
mod tests;

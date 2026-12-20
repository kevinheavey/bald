//! MinGW translates several operands into one /osversion and one
//! /subsystem. Select the text first: a rejected name can still supply
//! the winning version, and an invalid component may be overwritten.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::slash;
use bald_args_pe_values::mingw::VersionComponent;
use bald_args_state::ParseState;

#[derive(Default)]
struct Pair<'a> {
    major: Option<&'a str>,
    minor: Option<&'a str>,
}

#[derive(Default)]
pub struct Versions<'a> {
    os: Pair<'a>,
    subsystem: Pair<'a>,
    last_subsystem: Option<&'a str>,
    components: bool,
}

impl<'a> Versions<'a> {
    pub fn record(
        &mut self,
        arg: &'a str,
        next: impl FnOnce() -> Option<&'a str>,
        state: &mut ParseState<'_>,
    ) -> Result<bool> {
        let (name, joined) = arg.split_once('=').map_or((arg, None), |(name, value)| (name, Some(value)));
        let operand = || joined.or_else(next).ok_or_else(|| anyhow::anyhow!("{name} requires an argument"));
        if name.trim_start_matches('-') == "subsystem" {
            let value = operand()?;
            self.last_subsystem = Some(value);
            if let Some((_, version)) = value.split_once(':').filter(|(_, version)| !version.is_empty()) {
                let (major, minor) = version.split_once('.').map_or((version, None), |(a, b)| (a, Some(b)));
                self.subsystem.major = Some(major);
                self.subsystem.minor = minor.or(self.subsystem.minor);
            }
            return Ok(true);
        }
        let Some(component) = VersionComponent::parse(name) else { return Ok(false) };
        let field = match component {
            VersionComponent::OsMajor => &mut self.os.major,
            VersionComponent::OsMinor => &mut self.os.minor,
            VersionComponent::SubsystemMajor => &mut self.subsystem.major,
            VersionComponent::SubsystemMinor => &mut self.subsystem.minor,
            VersionComponent::ImageMajor | VersionComponent::ImageMinor => return Ok(false),
        };
        *field = Some(operand()?);
        self.components = true;
        state.pe.header.gnu_explicit |= component.explicit();
        state.pe.gnu_pe_option.get_or_insert_with(|| name.to_owned());
        Ok(true)
    }

    /// MinGW emits at most two options, regardless of the number of
    /// occurrences. Use the real COFF handler for validation, defaults and
    /// replacement by --Xlink, just as for options in a response file.
    pub fn apply(self, state: &mut ParseState<'_>, diagnostics: &Diagnostics, flags: &mut slash::Flags) -> Result<()> {
        let mut emit = |option: &str| -> Result<()> {
            anyhow::ensure!(
                slash::handle(option, state, diagnostics, flags)?,
                "unrecognized MinGW translation: {option}"
            );
            Ok(())
        };
        if self.components {
            emit(&format!("/osversion:{}", self.os))?;
            let value = self.last_subsystem.unwrap_or("default");
            let name = value.split_once(':').map_or(value, |(name, _)| name);
            emit(&format!("/subsystem:{name},{}", self.subsystem))?;
        } else if let Some(value) = self.last_subsystem {
            // Only the last name contributes a version in this mode.
            let (name, version) = value.split_once(':').unwrap_or((value, ""));
            if version.is_empty() {
                emit(&format!("/subsystem:{name}"))?;
            } else {
                emit(&format!("/subsystem:{name},{version}"))?;
            }
        }
        Ok(())
    }
}

impl std::fmt::Display for Pair<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.major.unwrap_or("6"), self.minor.unwrap_or("0"))
    }
}

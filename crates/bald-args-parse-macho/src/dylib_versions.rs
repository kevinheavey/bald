//! ld64 validates the last operand for each dylib identity field after option collection.

use anyhow::Result;
use bald_args_macho::MachoArgs;
use bald_args_output_mode::OutputMode;
use bald_args_values::parse_dylib_version;

pub struct DylibVersions<'arg>(Result<Fields<'arg>, &'static str>);

#[derive(Default)]
struct Fields<'arg> {
    compatibility: Option<Operand<'arg>>,
    current: Option<Operand<'arg>>,
}

struct Operand<'arg> {
    name: &'static str,
    value: &'arg str,
}

impl Operand<'_> {
    fn resolve(&self, wrong_output: bool) -> Result<u32, String> {
        let reason = if wrong_output {
            "only valid with -dylib"
        } else if let Ok(version) = parse_dylib_version(self.value) {
            return Ok(version);
        } else {
            "malformed version"
        };
        Err(format!("{} {}: {reason}", self.name, self.value))
    }
}

impl Default for DylibVersions<'_> {
    fn default() -> Self {
        Self(Ok(Fields::default()))
    }
}

impl<'arg> DylibVersions<'arg> {
    pub fn take_option(&mut self, arg: &str, argv: &mut impl Iterator<Item = &'arg str>) -> bool {
        let Ok(fields) = &mut self.0 else { return false };
        let (name, winner) = match arg {
            "-current_version" => ("-current_version", &mut fields.current),
            "-dylib_current_version" => ("-dylib_current_version", &mut fields.current),
            "-compatibility_version" => ("-compatibility_version", &mut fields.compatibility),
            "-dylib_compatibility_version" => ("-dylib_compatibility_version", &mut fields.compatibility),
            _ => return false,
        };
        match argv.next() {
            Some(value) => *winner = Some(Operand { name, value }),
            None => self.0 = Err(name),
        }
        true
    }

    pub fn missing_operand(&self) -> Option<&'static str> {
        self.0.as_ref().err().copied()
    }

    #[inline]
    pub fn finish(self, macho: &mut MachoArgs, mode: OutputMode) -> Result<()> {
        let fields = self.0.map_err(|name| match macho.selected_platform_error(mode.relocatable()) {
            Some(platform) => anyhow::anyhow!("{name}: missing argument\n{platform}"),
            None => anyhow::anyhow!("{name}: missing argument"),
        })?;
        if fields.compatibility.is_some() || fields.current.is_some() {
            fields.apply(macho, mode)?;
        }
        Ok(())
    }
}

impl Fields<'_> {
    fn apply(self, macho: &mut MachoArgs, mode: OutputMode) -> Result<()> {
        // With no Mach-O selector the native driver can still link an ELF input.
        // In that case the selected backend owns the output-kind check.
        let wrong_output = macho.uses_macho_options() && (!mode.shared() || macho.bundle);
        let compatibility = self.compatibility.map(|op| op.resolve(wrong_output)).transpose();
        let current = self.current.map(|op| op.resolve(wrong_output)).transpose();
        let message = match (compatibility, current) {
            (Ok(compatibility), Ok(current)) => {
                macho.compatibility_version = compatibility;
                macho.current_version = current;
                return Ok(());
            }
            (Err(first), Err(second)) => format!("{first}\n{second}"),
            (Err(one), _) | (_, Err(one)) => one,
        };
        if let Some(message) = macho.selected_platform_error(mode.relocatable()) {
            return Err(anyhow::Error::msg(message));
        }
        macho.check_undefined_treatment()?;
        Err(anyhow::Error::msg(message))
    }
}

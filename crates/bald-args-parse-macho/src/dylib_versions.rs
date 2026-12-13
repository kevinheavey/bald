//! ld64 validates the last operand for each dylib identity field after option collection.

use anyhow::Result;
use bald_args_macho::MachoArgs;
use bald_args_output_mode::OutputMode;
use bald_args_state::ParseState;
use bald_args_values::parse_dylib_version;
use bald_driver_options::Driver;
use bald_input_format::InputFormat;

/// How a link decides its inputs are Mach-O: a detector reads the inputs,
/// in parallel, on the `Par` the link's parse runs on.
pub enum Target<'a> {
    Options,
    Inputs(&'a mut Option<InputFormat>, Detect, &'a bald_par::Par),
    Macho,
}

type Detect = fn(&bald_par::Par, &ParseState<'_>) -> Option<InputFormat>;

// Keep the indirect call isolated for the input priority proof.
#[inline(always)]
fn call_detector(detect: Detect, par: &bald_par::Par, state: &ParseState<'_>) -> Option<InputFormat> {
    detect(par, state)
}

impl<'a> Target<'a> {
    pub fn for_link(frontend: &'a mut Option<InputFormat>, detect: Detect, par: &'a bald_par::Par) -> Self {
        match *frontend {
            Some(InputFormat::Macho) => Self::Macho,
            None => Self::Inputs(frontend, detect, par),
            _ => Self::Options,
        }
    }

    pub fn for_driver(self, driver: Driver) -> Self {
        match self {
            Self::Inputs(..) if driver != Driver::Native => Self::Options,
            target @ (Self::Options | Self::Inputs(..) | Self::Macho) => target,
        }
    }

    #[cold]
    fn confirms_macho(self, state: &ParseState<'_>) -> bool {
        match self {
            Self::Options => false,
            Self::Macho => true,
            Self::Inputs(frontend, detect, par) => {
                *frontend = call_detector(detect, par, state);
                *frontend == Some(InputFormat::Macho)
            }
        }
    }
}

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
    pub fn finish_parse(&self, state: &mut ParseState<'_>, target: Target<'_>) -> Result<()> {
        let mode = state.common.mode;
        let result = self.finish(&mut state.macho, mode);
        if result.is_err() && target.confirms_macho(state) && !state.macho.uses_macho_options() {
            return self.finish_for(&mut state.macho, mode, true);
        }
        result
    }

    #[inline]
    pub fn finish(&self, macho: &mut MachoArgs, mode: OutputMode) -> Result<()> {
        self.finish_for(macho, mode, macho.uses_macho_options())
    }

    #[inline]
    fn finish_for(&self, macho: &mut MachoArgs, mode: OutputMode, selected: bool) -> Result<()> {
        let platform = || if selected { macho.platform_error(mode.relocatable()) } else { None };
        let fields = self.0.as_ref().map_err(|name| match platform() {
            Some(platform) => anyhow::anyhow!("{name}: missing argument\n{platform}"),
            None => anyhow::anyhow!("{name}: missing argument"),
        })?;
        if fields.compatibility.is_some() || fields.current.is_some() {
            fields.apply(macho, mode, selected)?;
        }
        Ok(())
    }
}

impl Fields<'_> {
    fn apply(&self, macho: &mut MachoArgs, mode: OutputMode, selected: bool) -> Result<()> {
        // With no Mach-O selector the native driver can still link an ELF input.
        // In that case the selected backend owns the output-kind check.
        let wrong_output = selected && (!mode.shared() || macho.bundle);
        let compatibility = self.compatibility.as_ref().map(|op| op.resolve(wrong_output)).transpose();
        let current = self.current.as_ref().map(|op| op.resolve(wrong_output)).transpose();
        let message = match (compatibility, current) {
            (Ok(compatibility), Ok(current)) => {
                macho.compatibility_version = compatibility;
                macho.current_version = current;
                return Ok(());
            }
            (Err(first), Err(second)) => format!("{first}\n{second}"),
            (Err(one), _) | (_, Err(one)) => one,
        };
        if selected && let Some(message) = macho.platform_error(mode.relocatable()) {
            return Err(anyhow::Error::msg(message));
        }
        macho.check_undefined_treatment()?;
        Err(anyhow::Error::msg(message))
    }
}

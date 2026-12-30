//! ld64 validates the last operand for each dylib identity field after option collection.

use anyhow::Result;
use bald_args_macho::MachoArgs;
use bald_args_macho_numbers::parse_dylib_version;
use bald_args_output_mode::OutputMode;
use bald_args_state::ParseState;
use bald_driver_options::Driver;
use bald_input_format::InputFormat;
use std::fmt;

/// Reads the inputs in parallel, on the `Par` the link's parse runs on.
pub struct Detector<'a> {
    detect: Detect,
    par: &'a bald_par::Par,
}

type Detect = fn(&bald_par::Par, &ParseState<'_>) -> Option<InputFormat>;

impl Detector<'_> {
    fn read(&self, state: &ParseState<'_>) -> Option<InputFormat> {
        (self.detect)(self.par, state)
    }
}

/// How a link decides that its inputs are Mach-O.
pub enum Target<'a> {
    Options,
    Inputs(&'a mut Option<InputFormat>, Detector<'a>),
    Macho,
}

impl<'a> Target<'a> {
    pub fn for_link(frontend: &'a mut Option<InputFormat>, detect: Detect, par: &'a bald_par::Par) -> Self {
        Self::unless_known(frontend, Detector { detect, par })
    }

    fn unless_known(frontend: &'a mut Option<InputFormat>, detector: Detector<'a>) -> Self {
        match *frontend {
            Some(InputFormat::Macho) => Self::Macho,
            None => Self::Inputs(frontend, detector),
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
            Self::Inputs(frontend, detector) => {
                *frontend = detector.read(state);
                *frontend == Some(InputFormat::Macho)
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Spelling {
    Current,
    DylibCurrent,
    Compatibility,
    DylibCompatibility,
}

impl Spelling {
    fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-current_version" => Self::Current,
            "-dylib_current_version" => Self::DylibCurrent,
            "-compatibility_version" => Self::Compatibility,
            "-dylib_compatibility_version" => Self::DylibCompatibility,
            _ => return None,
        })
    }

    fn name(self) -> &'static str {
        match self {
            Self::Current => "-current_version",
            Self::DylibCurrent => "-dylib_current_version",
            Self::Compatibility => "-compatibility_version",
            Self::DylibCompatibility => "-dylib_compatibility_version",
        }
    }
}

/// The last request for each field, or the first option with no operand.
pub struct DylibVersions<'arg>(Result<Fields<'arg>, Spelling>);

#[derive(Default)]
struct Fields<'arg> {
    compatibility: Option<Operand<'arg>>,
    current: Option<Operand<'arg>>,
}

#[derive(Clone, Copy)]
struct Operand<'arg> {
    option: Spelling,
    value: &'arg str,
}

impl<'arg> Operand<'arg> {
    fn resolve(request: Option<Self>) -> Result<Option<u32>, Self> {
        let Some(operand) = request else { return Ok(None) };
        if let Ok(version) = parse_dylib_version(operand.value) { Ok(Some(version)) } else { Err(operand) }
    }
}

/// Why the requests are refused, by the first check that fails.
enum Refusal<'arg> {
    Missing { option: Spelling, platform: Option<&'static str> },
    Link(&'static str),
    One(Operand<'arg>),
    Both(Operand<'arg>, Operand<'arg>),
}

impl fmt::Display for Operand<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}: malformed version", self.option.name(), self.value)
    }
}

impl Refusal<'_> {
    fn after(self, earlier: Option<&'static str>) -> Self {
        match earlier {
            Some(message) => Self::Link(message),
            None => self,
        }
    }

    #[cold]
    fn into_error(self) -> anyhow::Error {
        match self {
            Self::Missing { option, platform: Some(platform) } => {
                anyhow::anyhow!("{}: missing argument\n{platform}", option.name())
            }
            Self::Missing { option, platform: None } => anyhow::anyhow!("{}: missing argument", option.name()),
            Self::Link(message) => anyhow::Error::msg(message),
            Self::One(one) => anyhow::Error::msg(one.to_string()),
            Self::Both(first, second) => anyhow::anyhow!("{first}\n{second}"),
        }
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
        let Some(option) = Spelling::parse(arg) else { return false };
        match (argv.next(), option) {
            (Some(value), Spelling::Current | Spelling::DylibCurrent) => {
                fields.current = Some(Operand { option, value });
            }
            (Some(value), Spelling::Compatibility | Spelling::DylibCompatibility) => {
                fields.compatibility = Some(Operand { option, value });
            }
            (None, _) => self.0 = Err(option),
        }
        true
    }

    pub fn missing_operand(&self) -> Option<&'static str> {
        match &self.0 {
            Ok(_) => None,
            Err(option) => Some(option.name()),
        }
    }

    #[inline]
    pub fn finish_parse(&self, state: &mut ParseState<'_>, target: Target<'_>) -> Result<()> {
        self.settle(state, target).map_err(Refusal::into_error)
    }

    #[inline]
    fn settle(&self, state: &mut ParseState<'_>, target: Target<'_>) -> Result<(), Refusal<'arg>> {
        let mode = state.common.mode;
        let selected = state.macho.uses_macho_options();
        let Err(refusal) = self.finish_for(&mut state.macho, mode, selected) else { return Ok(()) };
        if target.confirms_macho(state) && !selected {
            return self.finish_for(&mut state.macho, mode, true);
        }
        Err(refusal)
    }

    pub fn finish(&self, macho: &mut MachoArgs, mode: OutputMode) -> Result<()> {
        let selected = macho.uses_macho_options();
        self.finish_for(macho, mode, selected).map_err(Refusal::into_error)
    }

    #[inline]
    fn finish_for(&self, macho: &mut MachoArgs, mode: OutputMode, selected: bool) -> Result<(), Refusal<'arg>> {
        match &self.0 {
            Ok(Fields { compatibility: None, current: None }) => Ok(()),
            Ok(fields) => fields.apply(macho, mode, selected),
            Err(option) => {
                let platform = if selected { macho.platform_error(mode.relocatable()) } else { None };
                Err(Refusal::Missing { option: *option, platform })
            }
        }
    }
}

impl<'arg> Fields<'arg> {
    fn apply(&self, macho: &mut MachoArgs, mode: OutputMode, selected: bool) -> Result<(), Refusal<'arg>> {
        // Only a dylib records them. Apple's ld checks and then ignores them
        // for other outputs (lld refuses), and SQLite's configure asks whether
        // the linker knows them by linking an executable.
        let compatibility = Operand::resolve(self.compatibility);
        let current = Operand::resolve(self.current);
        let refusal = match (compatibility, current) {
            (Ok(compatibility), Ok(current)) => {
                macho.compatibility_version = compatibility;
                macho.current_version = current;
                return Ok(());
            }
            (Err(first), Err(second)) => Refusal::Both(first, second),
            (Err(one), Ok(_)) | (Ok(_), Err(one)) => Refusal::One(one),
        };
        Err(refusal.after(link_error(macho, mode, selected)))
    }
}

/// The errors that ld64.lld reports before it reads the versions.
fn link_error(macho: &MachoArgs, mode: OutputMode, selected: bool) -> Option<&'static str> {
    if selected && let Some(message) = macho.platform_error(mode.relocatable()) {
        return Some(message);
    }
    macho.undefined_treatment_error()
}

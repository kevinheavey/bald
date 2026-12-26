//! Words after `-z` that ask for a property of the x86 output or for its layout.
use bald_args_state::ElfLinkState;
use bald_args_targets::TargetOption;
use bald_layout_control::SeparateCode;

pub enum Feature {
    /// Landing pads for indirect branches.
    Landing,
    /// The same, only in the PLT.
    LandingPlt,
    ShadowStack,
    Separate(SeparateCode),
    ReportRelative,
    PlainPlt,
    /// Returns in the PLT, against branch prediction. The parser refuses it with `ibt` in the end.
    Retpoline,
    KeepEndbr,
    RepeatedLocals,
    Unsealed,
    /// GNU ld 2.39 and later bind protected data locally in any case.
    LocalProtected,
    /// Other modules cannot see `__start_` and `__stop_` symbols.
    HiddenMarkers,
}

impl Feature {
    pub fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "ibt" => Self::Landing,
            "ibtplt" => Self::LandingPlt,
            "shstk" => Self::ShadowStack,
            "separate-loadable-segments" => Self::Separate(SeparateCode::Loadable),
            "separate-code" => Self::Separate(SeparateCode::Code),
            "noseparate-code" => Self::Separate(SeparateCode::Off),
            "report-relative-reloc" => Self::ReportRelative,
            "nomark-plt" => Self::PlainPlt,
            "retpolineplt" => Self::Retpoline,
            "norewrite-endbr" => Self::KeepEndbr,
            "nounique-symbol" => Self::RepeatedLocals,
            "nomemory-seal" => Self::Unsealed,
            "noextern-protected-data" => Self::LocalProtected,
            "start-stop-visibility=hidden" => Self::HiddenMarkers,
            _ => return None,
        })
    }

    /// Bald checks that the output has a target with this option.
    fn target(&self) -> Option<TargetOption> {
        match self {
            Self::Landing => Some(TargetOption::Ibt),
            Self::LandingPlt => Some(TargetOption::Ibtplt),
            Self::ShadowStack => Some(TargetOption::Shstk),
            Self::PlainPlt => Some(TargetOption::NomarkPlt),
            Self::KeepEndbr => Some(TargetOption::NorewriteEndbr),
            Self::LocalProtected => Some(TargetOption::NoexternProtectedData),
            Self::Separate(_)
            | Self::ReportRelative
            | Self::Retpoline
            | Self::RepeatedLocals
            | Self::Unsealed
            | Self::HiddenMarkers => None,
        }
    }

    pub fn set(self, link: &mut ElfLinkState) {
        let z = &mut link.z;
        match self {
            Self::Landing => {
                z.flags.cet.ibt = true;
                z.flags.cet.ibt_plt = true;
            }
            Self::LandingPlt => z.flags.cet.ibt_plt = true,
            Self::ShadowStack => z.flags.cet.shstk = true,
            Self::Separate(kind) => z.separate_code = Some(kind),
            Self::ReportRelative => z.flags.report_relative = true,
            Self::PlainPlt => z.mark_plt = false,
            Self::Retpoline => z.flags.cet.retpoline_plt = true,
            Self::KeepEndbr => z.flags.cet.rewrite_endbr = false,
            Self::RepeatedLocals => z.flags.unique_locals = false,
            Self::Unsealed => z.flags.memory_seal = Some(false),
            Self::HiddenMarkers => z.flags.symbols.start_stop_visibility = Some(2),
            Self::LocalProtected => {}
        }
        if let Some(name) = self.target() {
            link.args.target_options.retain(|&item| item != name);
            link.args.target_options.push(name);
        }
    }
}

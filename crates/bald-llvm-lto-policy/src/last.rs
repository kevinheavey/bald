//! A link's last compilation, which the next would repeat if LLVM's input is the same.
use crate::native::{File, same_code};
use bald_lto_request::{self as request_data, STRING_COUNT, Strings, decode::Request};

type Comdats = Vec<(usize, Vec<u8>)>;

/// Everything one compilation gives LLVM.
pub struct Asked {
    settings: [u32; 5],
    strings: [Vec<u8>; STRING_COUNT],
    /// Each module's name, and where its bitcode is.
    modules: Vec<(Vec<u8>, usize, usize)>,
    discarded: Comdats,
    /// The COMDATs kept visible, and those rejected.
    selected: (Comdats, Comdats),
    pub resolutions: Vec<Vec<u8>>,
}
impl Asked {
    pub fn new<'a>(
        request: &Request<'_>,
        bitcode: impl Iterator<Item = &'a [u8]>,
        selected: (Comdats, Comdats),
        resolutions: Vec<Vec<u8>>,
    ) -> Self {
        let modules = request.modules.iter().zip(bitcode);
        Self {
            settings: request.settings.words(),
            strings: request.strings.into_wire().map(<[u8]>::to_vec),
            modules: modules
                .map(|(module, bytes)| (module.identifier.to_vec(), bytes.as_ptr() as usize, bytes.len()))
                .collect(),
            discarded: request.discarded_comdats.clone(),
            selected,
            resolutions,
        }
    }
    /// Whether the compilation leaves nothing but its objects. The files of
    /// others can show more of the resolutions than their objects do.
    fn only_objects(&self) -> bool {
        const FILES: u32 = request_data::INDEX_ONLY
            | request_data::EMIT_INDEXES
            | request_data::EMIT_IMPORTS
            | request_data::EMIT_LLVM
            | request_data::EMIT_ASM
            | request_data::SAVE_MACHO_OBJECTS
            | request_data::DEBUG_PASS_MANAGER;
        self.settings[0] & FILES == 0 && Strings::from_wire(self.strings.each_ref()).temps.is_empty()
    }
}

/// What LLVM was given last and what it warned of, if the same again would
/// only repeat its objects. The bitcode must stay where it was.
#[derive(Default)]
pub struct Last(Option<(Asked, Vec<String>)>);
impl Last {
    /// The last compilation's warnings, if LLVM would make of `now`, whose
    /// modules have the symbols of `files`, what it made then.
    pub fn again(&self, now: &Asked, files: &[File<'_>]) -> Option<&[String]> {
        let (last, warnings) = self.0.as_ref()?;
        ((last.settings, &last.strings, &last.modules) == (now.settings, &now.strings, &now.modules)
            && (&last.discarded, &last.selected) == (&now.discarded, &now.selected)
            && same_code(files, &last.resolutions, &now.resolutions))
        .then_some(warnings)
    }
    /// Remember a compilation that `printed` nothing else than `warnings`.
    pub fn set(&mut self, asked: Asked, warnings: Vec<String>, printed: bool) {
        self.0 = (!printed && asked.only_objects()).then_some((asked, warnings));
    }
}

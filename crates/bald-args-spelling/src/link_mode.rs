//! Link-mode switches after the driver has resolved the spelling. Preserve
//! the extra effects of --dll and -Ur even when the output kind is the same.

pub enum LinkMode {
    Static,
    Archive,
    Dynamic,
    Pie,
    Executable,
    Shared { dll: bool },
    Relocatable { constructors: bool },
}

impl LinkMode {
    #[inline]
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-static" | "--static" => Self::Static,
            "-Bstatic" | "-dn" | "-non_shared" => Self::Archive,
            "-Bdynamic" | "-dy" | "-call_shared" => Self::Dynamic,
            "-pie" | "--pic-executable" => Self::Pie,
            "-no-pie" | "--no-pie" | "-nopie" | "--nopie" => Self::Executable,
            "-shared" | "--shared" | "-Bshareable" => Self::Shared { dll: false },
            "--dll" => Self::Shared { dll: true },
            "-r" | "--relocatable" | "-i" => Self::Relocatable { constructors: false },
            "-Ur" => Self::Relocatable { constructors: true },
            _ => return None,
        })
    }
}

//! GCC passes the plugin even when nothing uses LTO. Recognize only the
//! standard driver prefix, before positional inputs. Never load a plugin.
use crate::files::Files;
use crate::options::{self, Flags};
use crate::{Driver, Error, Error::Unsupported};
use std::path::Path;

pub(super) fn parse<'a>(driver: Driver, words: &'a [String], files: &mut Files<'_>) -> Result<Flags<'a>, Error> {
    let [flag, plugin, wrapper, resolution, rest @ ..] = words else {
        return options::parse(driver, words);
    };
    if flag != "-plugin" || driver != Driver::Gnu {
        return options::parse(driver, words);
    }
    let bad = || Unsupported("expected GCC's ordinary linker plugin options".into());
    let plugin = Path::new(plugin);
    let wrapper = Path::new(wrapper.strip_prefix("-plugin-opt=").ok_or_else(bad)?);
    let resolution = Path::new(resolution.strip_prefix("-plugin-opt=-fresolution=").ok_or_else(bad)?);
    if !plugin.is_absolute()
        || !plugin.ends_with("liblto_plugin.so")
        || wrapper != plugin.with_file_name("lto-wrapper")
        || !resolution.is_absolute()
    {
        return Err(bad());
    }
    const PASS: &str = "-plugin-opt=-pass-through=";
    let n = rest.iter().take_while(|word| word.starts_with(PASS)).count();
    let flags = options::parse(driver, &rest[n..])?;
    if flags.chroot.is_some() {
        return Err(bad());
    }
    for arg in &rest[..n] {
        let name = &arg[PASS.len()..];
        let (name, library) = if let Some(lib) = name.strip_prefix("-l") {
            (lib, true)
        } else if Path::new(name).is_absolute() && name.ends_with(".a") {
            (name, false)
        } else {
            return Err(bad());
        };
        if !flags.operands.iter().any(|op| op.name == name && op.library == library) {
            return Err(Unsupported(format!("plugin pass-through without an input: {arg}")));
        }
    }
    // Preserve the actual SDK files in a capture. The resolution path is
    // a temporary output name. It has no role in a native-only link.
    files.require(plugin)?;
    files.require(wrapper)?;
    Ok(flags)
}

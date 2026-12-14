//! GCC passes the plugin even when nothing uses LTO. Recognize only the
//! standard driver prefix, before positional inputs. Never load a plugin.
//! The caller must rule out plugin-claimable objects in the whole input set.
use crate::{
    Driver, Error,
    Error::Unsupported,
    Files, GccPlugin,
    options::{self, Flags},
};
use std::path::Path;

pub(super) fn parse<'a>(
    driver: Driver,
    words: &'a [String],
    files: &mut Files<'_>,
) -> Result<(Flags<'a>, Option<GccPlugin>), Error> {
    let [flag, plugin, wrapper, resolution, rest @ ..] = words else {
        return Ok((options::parse(driver, words)?, None));
    };
    if flag != "-plugin" || driver != Driver::Gnu {
        return Ok((options::parse(driver, words)?, None));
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
    if flags.chroot.is_some() || flags.shared && flags.soname.is_none() {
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
    let plugin = GccPlugin {
        plugin: (plugin.to_owned(), files.require(plugin)?),
        wrapper: (wrapper.to_owned(), files.require(wrapper)?),
    };
    Ok((flags, Some(plugin)))
}

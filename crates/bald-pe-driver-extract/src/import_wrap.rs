//! Resolve optional wrapped import roots after every default library is indexed.
use anyhow::Result;
use bald_coff_archive::{Member, ShortImport, parse_short_import};
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_input_load::InputContext;
use bald_pe_extract_types::{ExtractionCache, ParsedCoff};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::PathBuf;
use std::sync::Arc;

#[derive(Default)]
pub struct Roots {
    decided: FxHashSet<Vec<u8>>,
}
struct Pending {
    commands: Vec<String>,
    imports: Vec<ShortImport>,
    restart: bool,
}
impl Pending {
    /// Short imports have no transitive object references. Attach the selected
    /// provider and alias to the final inputs without replaying extraction.
    fn append<'a>(
        mut self,
        context: &InputContext<'a>,
        objects: &mut Vec<ParsedCoff<'a>>,
        imports: &mut Vec<ShortImport>,
        paths: &mut Vec<PathBuf>,
        datas: &mut Vec<&'a [u8]>,
    ) -> Result<bool> {
        let bytes = if self.commands.is_empty() {
            None
        } else {
            let bytes = bald_pe_driver_directives::object(objects[0].header.machine, &self.commands)?;
            Some(context.storage().retain(bytes).as_slice())
        };
        if !self.restart {
            for import in &mut self.imports {
                import.library = bald_input_file_name::of_path(&paths[import.member.0]).into_owned();
            }
            imports.extend(self.imports);
            if let Some(bytes) = bytes {
                objects.push(Arc::new(bald_coff::CoffObject::parse("<wrap imports>", bytes)?));
            }
        }
        if let Some(bytes) = bytes {
            paths.push("<wrap imports>".into());
            datas.push(bytes);
        }
        Ok(self.restart)
    }
}
/// What the objects say of one `__wrap_` name and its IAT slot.
#[derive(Clone, Copy, Default)]
struct Wrapper {
    referenced: bool,
    defined: bool,
    bare_seen: bool,
}
/// The uses of every wrapper in `wrap`, from one pass over the symbols.
fn wrapper_symbols<'w>(objects: &[ParsedCoff<'_>], wrap: &'w [String], prefix: &str) -> FxHashMap<&'w [u8], Wrapper> {
    let mut named: FxHashMap<&[u8], Wrapper> = wrap.iter().map(|name| (name.as_bytes(), Wrapper::default())).collect();
    let prefix = format!("{prefix}__wrap_");
    for object in objects {
        for symbol in object.symbols.iter() {
            let weak = symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL;
            if !weak && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                continue;
            }
            let spelling = object.symbol_name(&symbol);
            let base = spelling.strip_prefix(b"__imp_");
            let slot = base.is_some();
            let Some(wrapper) =
                base.unwrap_or(spelling).strip_prefix(prefix.as_bytes()).and_then(|name| named.get_mut(name))
            else {
                continue;
            };
            let definition = symbol.section_number != 0 || symbol.value != 0;
            match (weak, slot) {
                (true, true) => wrapper.defined = true,
                (true, false) => wrapper.bare_seen = true,
                (false, true) => {
                    wrapper.referenced |= !definition;
                    wrapper.defined |= definition;
                }
                (false, false) => {
                    wrapper.bare_seen = true;
                    wrapper.defined |= definition;
                }
            }
        }
    }
    named
}
impl Roots {
    pub fn apply<'a>(
        &mut self,
        context: &InputContext<'a>,
        (objects, imports): (&mut Vec<ParsedCoff<'a>>, &mut Vec<ShortImport>),
        (paths, datas): (&mut Vec<PathBuf>, &mut Vec<&'a [u8]>),
        cache: &ExtractionCache<'_>,
        (wrap, i386, native_only): (&[String], bool, bool),
    ) -> Result<bool> {
        let Some(pending) = self.discover(objects, imports, cache, wrap, i386, native_only)? else {
            return Ok(false);
        };
        pending.append(context, objects, imports, paths, datas)
    }
    fn discover(
        &mut self,
        objects: &[ParsedCoff<'_>],
        imports: &[ShortImport],
        cache: &ExtractionCache<'_>,
        wrap: &[String],
        i386: bool,
        native_only: bool,
    ) -> Result<Option<Pending>> {
        if wrap.is_empty() {
            return Ok(None);
        }
        let prefix = if i386 { "_" } else { "" };
        let mut pending = Pending { commands: Vec::new(), imports: Vec::new(), restart: false };
        let named = wrapper_symbols(objects, wrap, prefix);
        let imported: FxHashSet<&[u8]> = imports.iter().map(|import| import.name.as_ref()).collect();
        for name in wrap {
            let target = format!("{prefix}__wrap_{name}");
            let slot = format!("__imp_{target}");
            if self.decided.contains(slot.as_bytes()) || imported.contains(target.as_bytes()) {
                continue;
            }
            let Wrapper { referenced, defined, bare_seen } = named[name.as_bytes()];
            if !referenced || defined {
                continue;
            }
            self.decided.insert(slot.as_bytes().to_vec());
            if cache.names.lookup(target.as_bytes()).and_then(|id| cache.definers.get(id)).is_some_and(Option::is_some)
            {
                // A native wrapper's archive provides its body, not an IAT slot.
                pending.commands.push(bald_coff_directive_option::DirectiveOption::Include.spell_str(&target));
                pending.restart = true;
            } else {
                let original = format!("__imp_{prefix}{name}");
                let original_name = format!("{prefix}{name}");
                let selected = imported.contains(original_name.as_bytes());
                let provider = cache
                    .names
                    .lookup(original.as_bytes())
                    .and_then(|id| cache.definers.get(id))
                    .and_then(Option::as_ref)
                    .and_then(|&(input, offset)| {
                        let archive = cache.archives.get(&input)?;
                        if let Member::Import(bytes) = archive.member(offset)? {
                            Some((input, offset, bytes))
                        } else {
                            None
                        }
                    });
                if !selected && let Some((input, offset, bytes)) = provider {
                    let mut import = parse_short_import(bytes)?;
                    import.member = (input, offset);
                    let slot_only = native_only
                        && !bare_seen
                        && cache.names.lookup(target.as_bytes()).is_none()
                        && !bald_coff::alternate_names(objects.iter().map(Arc::as_ref))?
                            .iter()
                            .any(|&(from, to)| from == target.as_bytes() || to == target.as_bytes());
                    if slot_only {
                        // No bare wrapper demand exists in the closed native
                        // graph. Alias only its IAT name; the DLL lookup keeps
                        // the original import name, ordinal and provider.
                        import.name = target.as_bytes().into();
                        pending.imports.push(import);
                        continue;
                    }
                    pending.imports.push(import);
                }
                // A short import has no ordinary foo thunk. GNU-format members
                // do: that thunk creates a strong __wrap_foo demand, so LLD
                // refuses a missing wrapper rather than falling back.
                if selected || provider.is_some() {
                    pending.commands.push(format!("/alternatename:{slot}={original}"));
                }
            }
        }
        Ok((!pending.commands.is_empty() || !pending.imports.is_empty()).then_some(pending))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;

    /// An object of external symbols, defined (section 1) or not.
    fn object(names: &[(String, bool)]) -> Vec<u8> {
        let mut bytes = vec![0; 60];
        bytes[..2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        bytes[2] = 1;
        bytes[8] = 60;
        bytes[12..16].copy_from_slice(&(names.len() as u32).to_le_bytes());
        let mut strings = vec![0; 4];
        for (name, defined) in names {
            let mut record = [0; 18];
            record[4..8].copy_from_slice(&(strings.len() as u32).to_le_bytes());
            record[12] = u8::from(*defined);
            record[16] = IMAGE_SYM_CLASS_EXTERNAL;
            bytes.extend_from_slice(&record);
            strings.extend_from_slice(name.as_bytes());
            strings.push(0);
        }
        let size = strings.len() as u32;
        strings[..4].copy_from_slice(&size.to_le_bytes());
        bytes.extend_from_slice(&strings);
        bytes
    }

    fn wrappers(names: &[(String, bool)], wrap: &[String], prefix: &str) -> Vec<[bool; 3]> {
        let bytes = object(names);
        let objects = [Arc::new(bald_coff::CoffObject::parse("a.obj", &bytes).unwrap())];
        let named = wrapper_symbols(&objects, wrap, prefix);
        wrap.iter()
            .map(|name| {
                let Wrapper { referenced, defined, bare_seen } = named[name.as_bytes()];
                [referenced, defined, bare_seen]
            })
            .collect()
    }

    #[test]
    fn wrapper_symbols_tell_slots_from_functions() {
        let wrap = ["a", "b", "c", "d"].map(String::from);
        let names = [("__imp___wrap_a", false), ("__wrap_b", true), ("__wrap_c", false), ("__imp___wrap_c", true)];
        let names = names.map(|(name, defined)| (name.to_string(), defined));
        assert_eq!(
            wrappers(&names, &wrap, ""),
            [[true, false, false], [false, true, true], [false, true, true], [false, false, false]]
        );
        // i386 spells them with one more underscore.
        assert_eq!(wrappers(&names, &wrap, "_"), [[false; 3]; 4]);
        assert_eq!(wrappers(&[("__imp____wrap_a".into(), false)], &wrap[..1], "_"), [[true, false, false]]);
    }

    /// Every symbol was once read for each name: a minute for these.
    #[test]
    #[cfg(target_os = "linux")]
    fn thousands_of_wrapped_names_read_the_symbols_once() {
        let ticks = || {
            let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
            let fields: Vec<_> = stat[stat.rfind(')').unwrap() + 2..].split(' ').collect();
            fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
        };
        let wrap: Vec<_> = (0..50_000).map(|i| format!("function_{i}")).collect();
        let names: Vec<_> = wrap.iter().map(|name| (format!("__wrap_{name}"), true)).collect();
        let bytes = object(&names);
        let objects = [Arc::new(bald_coff::CoffObject::parse("a.obj", &bytes).unwrap())];
        let before = ticks();
        let pending =
            Roots::default().discover(&objects, &[], &ExtractionCache::default(), &wrap, false, true).unwrap();
        assert!(pending.is_none());
        let ticks = ticks() - before;
        assert!(ticks < 300, "{ticks} clock ticks");
    }
}

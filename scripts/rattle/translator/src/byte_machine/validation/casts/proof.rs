use super::{Branch, Casts};
use anyhow::{Result, ensure};
use std::collections::BTreeSet;

const OWNERS: [(&str, &str, &str); 4] = [
    ("boxed", "alloc", "boxed-slice-BoxSlice"),
    ("gap", "alloc", "vec-gap-Gap"),
    ("string", "std", "string-String"),
    ("os", "std", "ffi-os_string-OsString"),
];

impl Casts {
    pub fn hidden(hidden: &str, imports: &mut BTreeSet<String>) -> Result<String> {
        let owners = hidden.split(',').filter(|s| !s.is_empty()).collect::<BTreeSet<_>>();
        let mut extra = String::new();
        ensure!(owners.iter().all(|k| OWNERS.iter().any(|(key, _, _)| key == k)), "unknown owned representation");
        for (key, library, ty) in OWNERS {
            if owners.contains(key) {
                imports.insert(format!("from Rattle.{library}.contracts use {ty}-read-Hidden\n"));
                extra.push_str(&format!("⦃the-{ty}-read : {ty}-read-Hidden {{𝓁}}⦄ → "));
            }
        }
        Ok(extra)
    }

    pub fn proof(&self) -> Result<String> {
        let mut text = include_str!("Header.antt").to_owned();
        let mut defs = String::new();
        let mut imports = BTreeSet::new();
        let mut needs = Vec::new();
        for m in self.accessors() {
            let get = format!("@prefix@rattle_byte_machine-impl-@error@-{}-returns", m.name);
            needs.push(format!("{get}-goal"));
            defs.push_str(&format!("\npub {get} {{𝓁}} : {get}-goal {{𝓁}}\n{get} k = refl\n"));
        }
        for c in &self.clients {
            let extra = Self::hidden(&c.hidden, &mut imports)?;
            let tag = &c.tag;
            let prefix = c.form.prefix.as_deref().unwrap_or_default();
            let first = if matches!(c.form.branch, Branch::Map) {
                format!("{tag}-map-requires-from_utf8_unchecked-requires")
            } else {
                format!("{tag}-from_utf8_unchecked-requires")
            };
            let error = if matches!(c.form.branch, Branch::Cursor) { prefix } else { "in-Err" };
            let second = format!("{tag}-from_utf8_unchecked-{error}-requires");
            needs.push(format!("{first}-goal"));
            let body = if prefix.is_empty() {
                include_str!("Map.antt")
            } else {
                needs.push(format!("{second}-goal"));
                include_str!("Split.antt")
            };
            defs.push('\n');
            defs.push_str(
                &body
                    .replace("@first@", &first)
                    .replace("@second@", &second)
                    .replace("@hidden@", &extra)
                    .replace("@generic@", if c.generic { " _" } else { "" })
                    .replace("@view@", &c.form.xs)
                    .replace("@front@", prefix)
                    .replace("@getter@", &self.getter.name),
            );
        }
        text.extend(imports);
        text.push_str("from Rattle.@crate@.crate.needs use\n    ");
        text.push_str(&needs.join(",\n    "));
        text.push('\n');
        text.push_str(&defs);
        Ok(text)
    }
}

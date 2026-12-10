use anyhow::{Context, Result, bail, ensure};
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE,
    IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ, IMAGE_SCN_MEM_WRITE,
};
use bald_pe_write_plan::OutSec;
use rustc_hash::FxHashMap;

const PERMISSIONS: u32 = 0xfe00_0000;

#[derive(Debug, PartialEq, Eq)]
struct Attributes {
    permissions: Option<u32>,
    alignment: Option<u32>,
}

fn parse(value: &[u8]) -> Result<(&[u8], Attributes)> {
    let mut fields = value.split(|&c| c == b',');
    let name = fields.next().filter(|name| !name.is_empty()).context("/SECTION requires a section name")?;
    let first = fields.next().context("/SECTION requires name,attributes")?;
    let (permissions, alignment) = if first.get(..6).is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"align=")) {
        (None, Some(first))
    } else {
        (Some(first), fields.next())
    };
    ensure!(fields.next().is_none(), "/SECTION accepts at most one alignment");
    let alignment = alignment.map(parse_alignment).transpose()?;
    let permissions = permissions.filter(|field| !field.is_empty()).map(parse_permissions).transpose()?;
    ensure!(permissions.is_some() || alignment.is_some(), "/SECTION requires attributes or alignment");
    Ok((name, Attributes { permissions, alignment }))
}

fn parse_alignment(field: &[u8]) -> Result<u32> {
    let digits = field
        .get(..6)
        .filter(|prefix| prefix.eq_ignore_ascii_case(b"align="))
        .and_then(|_| std::str::from_utf8(&field[6..]).ok())
        .context("/SECTION requires ALIGN=<number> after its attributes")?;
    let alignment = if let Some(hex) = digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16)
    } else {
        digits.parse::<u32>()
    }
    .context("/SECTION ALIGN requires a 32-bit integer")?;
    ensure!(alignment.is_power_of_two(), "/SECTION ALIGN must be a nonzero power of two");
    Ok(alignment)
}

fn parse_permissions(attributes: &[u8]) -> Result<u32> {
    let mut permissions = 0;
    for c in attributes {
        permissions |= match c.to_ascii_uppercase() {
            b'D' => 0x0200_0000,
            b'E' => 0x2000_0000,
            b'K' => 0x0400_0000,
            b'P' => 0x0800_0000,
            b'R' => 0x4000_0000,
            b'S' => 0x1000_0000,
            b'W' => 0x8000_0000,
            _ => bail!("unsupported /SECTION attribute `{}`", char::from(*c)),
        };
    }
    Ok(permissions)
}

#[derive(Default)]
pub struct Overrides<'a> {
    sections: FxHashMap<&'a [u8], Attributes>,
    has_alignment: bool,
}

impl<'a> Overrides<'a> {
    pub fn collect(objects: &'a [CoffObject<'_>]) -> Result<Self> {
        let mut overrides = Self::default();
        for object in objects {
            for value in object.directive_arguments(DirectiveOption::Section) {
                let (name, attributes) = value
                    .context("/SECTION requires a value")
                    .and_then(parse)
                    .with_context(|| format!("{}: invalid section directive", object.name))?;
                overrides.has_alignment |= attributes.alignment.is_some();
                overrides
                    .sections
                    .entry(name)
                    .and_modify(|current| {
                        current.permissions = attributes.permissions.or(current.permissions);
                        current.alignment = attributes.alignment.or(current.alignment);
                    })
                    .or_insert(attributes);
            }
        }
        Ok(overrides)
    }

    pub fn has_alignment(&self) -> bool {
        self.has_alignment
    }

    pub fn permissions(&self, name: &[u8]) -> Option<u32> {
        self.sections.get(name).and_then(|attrs| attrs.permissions)
    }

    pub fn apply_alignment(&self, sections: &mut [OutSec]) -> Option<u64> {
        if !self.has_alignment {
            return None;
        }
        for section in sections {
            if let Some(alignment) = self.alignment(&section.name) {
                section.align = section.align.max(alignment);
            }
        }
        self.alignment(b".reloc")
    }

    pub fn check_explicit_addresses(&self, sections: &[OutSec]) -> Result<()> {
        for section in sections.iter().filter(|section| section.size != 0) {
            if let Some(alignment) = self.alignment(&section.name) {
                ensure!(
                    section.rva.is_multiple_of(alignment),
                    "{}: explicit section address is not a multiple of /SECTION ALIGN",
                    String::from_utf8_lossy(&section.name)
                );
            }
        }
        Ok(())
    }

    pub fn apply_permissions(&self, sections: &mut [OutSec]) {
        if self.sections.is_empty() {
            return;
        }
        for section in sections {
            if let Some(permissions) = self.permissions(&section.name) {
                section.chars = (section.chars & !PERMISSIONS) | permissions;
            }
        }
    }

    fn alignment(&self, name: &[u8]) -> Option<u64> {
        self.sections.get(name).and_then(|attrs| attrs.alignment).map(u64::from)
    }
}

/// LLD gives the well-known name/characteristics pair its standard position.
pub fn standard_characteristics(name: &[u8]) -> Option<u32> {
    let data = IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ;
    Some(match name {
        b".text" => IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
        b".bss" => IMAGE_SCN_CNT_UNINITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE,
        b".data" | b".ctors" | b".dtors" => data | IMAGE_SCN_MEM_WRITE,
        b".rdata" | b".buildid" | b".cvinfo" | b".pdata" | b".idata" | b".edata" | b".didat" | b".rsrc" => data,
        b".reloc" => data | IMAGE_SCN_MEM_DISCARDABLE,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parses_all_memory_attributes_and_rejects_malformed_values() {
        assert_eq!(parse(b"prot,r").unwrap().1.permissions, Some(0x4000_0000));
        assert_eq!(parse(b".custom,DEKPRSW").unwrap().1.permissions, Some(PERMISSIONS));
        assert_eq!(parse(b"prot,r,align=8192").unwrap().1.alignment, Some(8192));
        assert_eq!(parse(b"prot,ALIGN=0x2000").unwrap().1, Attributes { permissions: None, alignment: Some(8192) });
        for value in [
            b"prot".as_slice(),
            b",R",
            b"prot,",
            b"prot,RX",
            b"prot,R,align=0",
            b"prot,R,align=12",
            b"prot,R,16",
            b"prot,R,align=16,align=32",
            b"prot,R,align=4294967296",
        ] {
            assert!(parse(value).is_err());
        }
    }
}

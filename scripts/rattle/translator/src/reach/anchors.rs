//! Match compiler records across a source edit. DefPathHashes alone do not
//! pin the location or order of two uses of the same item.
use super::*;

pub(super) struct Edit {
    pub range: Range<usize>,
    pub replacement: String,
    // A definition anchored at the old token should point at the new
    // keyword, past any inserted attribute.
    pub prefix: usize,
}
impl Edit {
    pub(super) fn token(token: &impl Spanned, text: &str) -> Self {
        Self { range: token.span().byte_range(), replacement: text.into(), prefix: 0 }
    }
}

pub(super) struct Change {
    pub file: PathBuf,
    pub report: Value,
    pub path: PathBuf,
    pub edits: Vec<Edit>,
}
impl Change {
    // Preserve both source anchors in every ordered body/reference row.
    // Exempt neither other bodies in the same file nor generic arguments.
    pub(super) fn relocate(&self, field: &str) -> Result<String> {
        let Some((file, byte)) = location(field) else { return Ok(field.to_owned()) };
        if Path::new(file) != self.path {
            return Ok(field.to_owned());
        }
        let mut updated = byte;
        for edit in &self.edits {
            if byte < edit.range.start {
                break;
            }
            if byte < edit.range.end {
                ensure!(byte == edit.range.start, "reference inside a replaced token");
                updated += edit.prefix;
                break;
            }
            updated = updated + edit.replacement.len() - edit.range.len();
        }
        Ok(format!("{file}:{updated}"))
    }
    pub fn expected(&self, line: &str) -> Result<String> {
        let mut fields = line.split('\t').collect::<Vec<_>>();
        if fields[0] == "U" {
            return Ok(line.to_owned());
        }
        ensure!(matches!(fields.as_slice(), ["D", _, _] | ["R", _, _, _, _, _]), "invalid binding row");
        let owner = self.relocate(fields[1])?;
        fields[1] = &owner;
        let reference;
        if fields[0] == "R" {
            reference = self.relocate(fields[3])?;
            fields[3] = &reference;
        }
        Ok(fields.join("\t"))
    }
}

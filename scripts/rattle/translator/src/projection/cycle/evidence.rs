//! A declaration is editable only when both Rust builds report the same
//! projection, the same nominal types, and the same set of impls.
use super::*;
use crate::storage::at;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Family {
    pub(super) key: String,
    pub(super) file: PathBuf,
    pub(super) owner: usize,
    pub(super) data: usize,
    pub(super) stack: usize,
    pub(super) row: usize,
    pub(super) inner: usize,
    pub(super) record_field: usize,
    pub(super) projection_field: usize,
    pub(super) storage: BTreeMap<String, usize>,
    pub(super) methods: BTreeMap<usize, String>,
    pub(super) borrows: BTreeMap<usize, (usize, String)>,
    equality: String,
    container: String,
}

fn grouped(rows: &str) -> impl Iterator<Item = Vec<&str>> {
    rows.lines().filter_map(|r| r.strip_prefix("assoc_cycle\t")).map(|row| row.split('\t').collect())
}

pub(super) fn parse(src: &Path, rows: &str, state: &str) -> Result<BTreeMap<String, Family>> {
    let mut result = BTreeMap::new();
    let mut files = BTreeSet::new();
    for fields in grouped(rows).filter(|f| f.first() == Some(&"family")) {
        let [_, phase, key, owner, data, stack, row, inner, record_field, projection_field, equality, container] =
            fields.as_slice()
        else {
            bail!("incomplete record cycle")
        };
        let (file, owner) = at(src, owner)?;
        ensure!(
            *phase == state && !key.is_empty() && !equality.is_empty() && !container.is_empty(),
            "invalid record cycle state"
        );
        ensure!(files.insert(file.clone()), "multiple record cycles in one module");
        let loc = |s: &str| -> Result<usize> {
            let (other, n) = at(src, s)?;
            ensure!(other == file, "record cycle spans multiple files");
            Ok(n)
        };
        let family = Family {
            key: key.to_string(),
            file: file.clone(),
            owner,
            data: loc(data)?,
            stack: loc(stack)?,
            row: loc(row)?,
            inner: loc(inner)?,
            record_field: loc(record_field)?,
            projection_field: loc(projection_field)?,
            storage: BTreeMap::new(),
            methods: BTreeMap::new(),
            borrows: BTreeMap::new(),
            equality: equality.to_string(),
            container: container.to_string(),
        };
        ensure!(result.insert(key.to_string(), family).is_none(), "duplicate record cycle");
    }
    for parts in grouped(rows).filter(|f| f.first() != Some(&"family")) {
        let [kind, key, start, rest @ ..] = parts.as_slice() else { bail!("incomplete record edge") };
        let family = result.get_mut(*key).context("record edge without a family")?;
        let (file, byte) = at(src, start)?;
        ensure!(file == family.file, "record edge in a different module");
        let unique = match (*kind, rest) {
            ("storage", [id]) => family.storage.insert(id.to_string(), byte).is_none(),
            ("methods", [role @ ("inherent" | "PartialEq" | "Eq")]) => {
                family.methods.insert(byte, role.to_string()).is_none()
            }
            ("borrow", [field, context]) => {
                let (owner, at) = at(src, field)?;
                ensure!(owner == file, "unknown field borrow");
                family.borrows.insert(byte, (at, context.to_string())).is_none()
            }
            _ => bail!("unrecognized record edge"),
        };
        ensure!(unique, "ambiguous record edge");
    }
    Ok(result)
}

impl Family {
    pub(super) fn check(&self, other: &Self) -> Result<()> {
        ensure!(
            self.key == other.key
                && self.file == other.file
                && self.container == other.container
                && self.equality == other.equality
                && self.storage.keys().eq(other.storage.keys())
                && self.methods.values().eq(other.methods.values())
                && self.borrows.values().map(|(_, k)| k).eq(other.borrows.values().map(|(_, k)| k)),
            "changed resolved projection or storage implementation for {}",
            self.key
        );
        Ok(())
    }
}

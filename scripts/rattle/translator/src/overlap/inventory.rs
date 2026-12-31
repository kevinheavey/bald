//! Compare fully resolved layouts and field uses independent of source
//! offsets. Code generation is allowed to move fields to their Rust offsets.
use super::*;
use serde::Serialize;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct Location {
    pub file: PathBuf,
    pub byte: usize,
}

fn at(src: &Path, s: &str) -> Result<Location> {
    let (path, byte) = crate::storage::at(src, s).context("union site must be explicit source")?;
    Ok(Location { file: path.strip_prefix(src)?.into(), byte })
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(super) struct Member {
    pub location: Location,
    pub ty: String,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub child: String,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(super) struct Shape {
    pub location: Location,
    pub identity: String,
    pub storage: bool,
    pub size: u64,
    pub align: u64,
    pub copy: bool,
    pub private: bool,
    pub generic: bool,
    pub fields: BTreeMap<String, Member>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(super) struct Operation {
    pub location: Location,
    pub end: usize,
    pub record: String,
    pub owner: String,
    pub make: bool,
    pub member: String,
    pub ty: String,
}

#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub(super) struct Inventory {
    pub shapes: BTreeMap<String, Shape>,
    pub operations: Vec<Operation>,
}

pub(super) fn roots(records: &str) -> Result<BTreeSet<String>> {
    let mut items = BTreeSet::new();
    for root in records.lines().filter_map(|l| l.strip_prefix("overlap_root\t")) {
        ensure!(
            !root.is_empty() && !root.contains(['|', '\t']) && items.insert(root.into()),
            "ambiguous union definition"
        );
    }
    Ok(items)
}

pub(super) fn read(src: &Path, report: &str, expected: &BTreeSet<String>, before: bool) -> Result<Inventory> {
    let mut complete = false;
    let mut roots = BTreeSet::new();
    let mut data = Inventory::default();
    for line in report.lines() {
        ensure!(!complete, "extra union evidence");
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["refuse", message] => bail!("union analysis: {message}"),
            ["root", name, is_union] => {
                ensure!(
                    is_union.parse::<bool>()? == before && roots.insert((*name).to_owned()),
                    "ambiguous union replacement"
                );
            }
            ["shape", kind @ ("storage" | "record"), key, site, size, align, copy, private, generic] => {
                let (id, _) = key.split_once('|').context("invalid union shape")?;
                let shape = Shape {
                    location: at(src, site)?,
                    identity: id.into(),
                    storage: *kind == "storage",
                    size: size.parse()?,
                    align: align.parse()?,
                    copy: copy.parse()?,
                    private: private.parse()?,
                    generic: generic.parse()?,
                    fields: BTreeMap::new(),
                };
                ensure!(
                    shape.size > 0
                        && shape.align.is_power_of_two()
                        && shape.size.is_multiple_of(shape.align)
                        && data.shapes.insert((*key).into(), shape).is_none(),
                    "invalid or repeated union shape {key}"
                );
            }
            ["member", key, name, site, ty, offset, size, align, child] => {
                let member = Member {
                    location: at(src, site)?,
                    ty: (*ty).into(),
                    offset: offset.parse()?,
                    size: size.parse()?,
                    align: align.parse()?,
                    child: (*child).into(),
                };
                let shape = data.shapes.get_mut(*key).context("absent union shape")?;
                ensure!(
                    member.align.is_power_of_two()
                        && member.align <= shape.align
                        && member.offset.is_multiple_of(member.align)
                        && member.offset.checked_add(member.size).is_some_and(|end| end <= shape.size)
                        && (!shape.storage || member.offset == 0)
                        && shape.fields.insert((*name).into(), member).is_none(),
                    "invalid union layout for {key}.{name}"
                );
            }
            ["operation", id, owner, kind, member, ty, lo, hi] => {
                let location = at(src, lo)?;
                let end = at(src, hi)?;
                let make = match (before, *kind) {
                    (true, "make") | (false, "made") => true,
                    (true, "read") | (false, "view") => false,
                    _ => bail!("unexpected union operation {kind}"),
                };
                ensure!(location.file == end.file && location.byte < end.byte, "invalid union operation");
                data.operations.push(Operation {
                    location,
                    end: end.byte,
                    record: (*id).into(),
                    owner: (*owner).into(),
                    make,
                    member: (*member).into(),
                    ty: (*ty).into(),
                });
            }
            ["complete"] => complete = true,
            _ => bail!("invalid union inventory"),
        }
    }
    ensure!(complete && roots == *expected, "incomplete union inventory");
    data.operations.sort_by(|a, b| a.location.cmp(&b.location));
    for root in roots {
        let mut shapes = data.shapes.values().filter(|s| s.identity == root);
        let shape = shapes.next().context("missing storage definition")?;
        ensure!(
            shapes.next().is_none() && shape.storage && shape.copy && shape.private,
            "expected private Copy union {root}"
        );
        let operations = || data.operations.iter().filter(|op| op.record == root);
        ensure!(
            operations().any(|op| op.make) && operations().any(|op| !op.make),
            "missing union constructor or reader for {root}"
        );
        if before {
            for op in operations() {
                let field = shape.fields.get(&op.member).context("unresolved union field")?;
                ensure!(
                    field.ty == op.ty && shape.location.file == op.location.file,
                    "indirect union use {root}.{}",
                    op.member
                );
            }
        }
    }
    Ok(data)
}

impl Inventory {
    pub fn compare(&self, after: &Inventory) -> Result<()> {
        ensure!(self.shapes.keys().eq(after.shapes.keys()), "changed set of union layouts");
        for (key, a) in &self.shapes {
            let b = &after.shapes[key];
            ensure!(
                (a.storage, a.size, a.align, a.copy, a.private, a.generic)
                    == (b.storage, b.size, b.align, b.copy, b.private, b.generic),
                "changed representation of {key}"
            );
            if a.storage {
                ensure!(b.fields.is_empty(), "unreplaced fields of {key}");
                continue;
            }
            ensure!(a.fields.keys().eq(b.fields.keys()), "changed field names for {key}");
            for (name, x) in &a.fields {
                let y = &b.fields[name];
                ensure!(
                    x.offset == y.offset
                        && x.size == y.size
                        && x.align == y.align
                        && x.ty == y.ty
                        && x.child == y.child,
                    "changed Rust field layout for {key}.{name}"
                );
            }
        }
        ensure!(self.operations.len() == after.operations.len(), "changed number of union operations");
        for (a, b) in self.operations.iter().zip(&after.operations) {
            ensure!(
                a.location.file == b.location.file
                    && a.record == b.record
                    && a.owner == b.owner
                    && a.make == b.make
                    && a.member == b.member
                    && a.ty == b.ty,
                "changed union operation {}.{} in {}",
                a.record,
                a.member,
                a.owner
            );
        }
        Ok(())
    }
}

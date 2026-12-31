//! Preserve an integer read through an internal C union without ever
//! materializing a potentially uninitialized sibling or the full member.
use super::*;
use crate::bridge::native::RecordLayout;
use std::alloc::Layout;

struct Part<'a> {
    name: &'a str,
    layout: Layout,
    fields: BTreeMap<&'a str, &'a str>,
    item: String,
    manifest: Value,
}

enum Kind<'a> {
    Member,
    Storage(&'a str, &'a Part<'a>),
    Frame(&'a str, &'a Part<'a>),
}

fn check(ty: &str, layout: Layout) -> String {
    let size = layout.size();
    let align = layout.align();
    format!(
        "const _: () = assert!(::core::mem::size_of::<{ty}>() == {size} && ::core::mem::align_of::<{ty}>() == {align});\n"
    )
}

fn number(value: &str) -> Result<usize> {
    let n = value.parse::<usize>()?;
    ensure!(n.to_string() == value, "noncanonical C layout");
    Ok(n)
}

fn part<'a>(raw: &'a str, kind: Kind<'_>) -> Result<Part<'a>> {
    let [name, bytes, boundary, members]: [&str; 4] =
        raw.split('|').collect::<Vec<_>>().try_into().ok().context("bad private C record")?;
    identifier(name)?;
    let layout = Layout::from_size_align(number(bytes)?, number(boundary)?)?;
    let mut record = RecordLayout::new();
    let mut fields = BTreeMap::new();
    let mut item = format!("#[repr(C)]\n#[derive(Clone, Copy)]\nstruct {name} {{\n");
    let mut checks = check(name, layout);
    let mut linked = false;
    let union = matches!(kind, Kind::Storage(..));
    for raw in members.split(',') {
        let (id, rest) = raw.split_once(':').context("missing view field")?;
        let (ty, n) = rest.rsplit_once(':').context("missing view offset")?;
        identifier(id)?;
        ensure!(fields.insert(id, ty).is_none(), "duplicate view field");
        let (text, field) = match kind {
            Kind::Frame(slot, part) | Kind::Storage(slot, part) if slot == id => {
                ensure!(ty == format!("self::{}", part.name), "wrong nested record");
                linked = true;
                if union {
                    ensure!(part.layout == layout, "union requires different storage");
                    (format!("::core::mem::MaybeUninit<{ty}>"), part.layout)
                } else {
                    (ty.to_owned(), part.layout)
                }
            }
            _ => {
                let field = records::field_layout(ty)?;
                ensure!(field.size() != 0, "empty view field");
                if union {
                    ensure!(
                        field.size() <= layout.size() && field.align() <= layout.align(),
                        "union member exceeds storage"
                    );
                    checks.push_str(&check(ty, field));
                    (format!("::core::marker::PhantomData<{ty}>"), Layout::new::<()>())
                } else {
                    (ty.to_owned(), field)
                }
            }
        };
        let offset = record.push(id, &text, field)?;
        let expected = if union { 0 } else { offset };
        ensure!(number(n)? == expected, "invalid view offset");
        item.push_str(&format!("    {id}: {text},\n"));
        checks.push_str(&format!("const _: () = assert!(::core::mem::offset_of!({name}, {id}) == {offset});\n"));
    }
    let (manifest, observed) = record.finish()?;
    ensure!(linked != matches!(kind, Kind::Member) && layout == observed, "inconsistent C view layout");
    item.push_str("}\n");
    item.push_str(&checks);
    Ok(Part { name, layout, fields, item, manifest })
}

fn attr(hint: &str) -> Result<&'static str> {
    match hint {
        "plain" => Ok(""),
        "inline" => Ok("#[inline] "),
        _ => bail!("unsupported view attribute"),
    }
}

pub(super) fn append(items: &mut Request, records: &BTreeMap<&str, (String, Value)>, fields: &[&str]) -> Result<()> {
    let ["view", path, owner, method, inline, helper, hint, outer, storage, child, slot, member, field, word] = *fields
    else {
        bail!("invalid C view evidence");
    };
    let modules = if path.is_empty() { vec![] } else { path.split("::").map(str::to_owned).collect::<Vec<_>>() };
    for segment in &modules {
        identifier(segment)?;
    }
    for name in [owner, method, helper, slot, member, field] {
        identifier(name)?;
    }
    let (_, base) = records.get(owner).context("missing view receiver")?;
    let child = part(child, Kind::Member)?;
    let storage = part(storage, Kind::Storage(member, &child))?;
    let outer = part(outer, Kind::Frame(slot, &storage))?;
    ensure!(
        base.get("packed").is_none()
            && base["size"].as_u64().is_some_and(|n| n >= outer.layout.size() as u64)
            && base["alignment"].as_u64().is_some_and(|n| n >= outer.layout.align() as u64),
        "view exceeds receiver"
    );
    ensure!(integer(word) && child.fields.get(field) == Some(&word), "invalid view result");
    let mut put = |key: String, item: String, evidence: Value| -> Result<()> {
        let key = Shape { name: format!("view::{path}::{key}"), record: false, promoted: None };
        let entry = Entry {
            modules: modules.clone(),
            private_wrapper: true,
            item,
            symbol: None,
            layout: None,
            inline: Some(evidence),
            address: None,
            variadic: None,
        };
        if let Some(old) = items.get(&key) {
            ensure!(*old == entry, "conflicting view definition {}", key.name);
        } else {
            items.insert(key, entry);
        }
        Ok(())
    };
    let frame = outer.name;
    let content = storage.name;
    let attr_helper = attr(hint)?;
    let attr_public = attr(inline)?;
    put(
        format!("method::{owner}::{helper}"),
        format!(
            "impl crate::{owner} {{\n    {attr_helper}unsafe fn {helper}(&self) -> &self::{content} {{ unsafe {{ &(*(self as *const Self).cast::<self::{frame}>()).{slot} }} }}\n}}"
        ),
        json!({"kind":"private C view","frame":frame,"field":slot,"storage":content}),
    )?;
    put(
        format!("method::{owner}::{method}"),
        format!(
            "impl crate::{owner} {{\n    {attr_public}pub unsafe fn {method}(&self) -> {word} {{ unsafe {{ (*self.{helper}().{member}.as_ptr()).{field} }} }}\n}}"
        ),
        json!({"kind":"union field","helper":helper,"member":member,"field":field,"result":word}),
    )?;
    for part in [outer, storage, child] {
        put(format!("type::{}", part.name), part.item, json!({"kind":"private record","layout":part.manifest}))?;
    }
    Ok(())
}

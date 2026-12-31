//! Close the record graph in the current consumer's evidence. Rebuild
//! the layout of each child before placing it in a parent. Rust size,
//! alignment and offset assertions also check the translated definitions.
use super::{identifier, integer, scalar};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    alloc::Layout,
    collections::{BTreeMap, BTreeSet},
};

struct Field<'a> {
    name: &'a str,
    public: bool,
    ty: &'a str,
    offset: usize,
}

impl<'a> Field<'a> {
    fn parse(field: &'a str) -> Result<Self> {
        // The type can have qualified names containing ::.
        let (access, rest) = field.split_once(':').context("missing C field name")?;
        let (ty, offset) = rest.rsplit_once(':').context("missing C field offset")?;
        let private = access.strip_prefix("private ");
        let name = private.unwrap_or(access);
        // A field such as `u64: u64` does not shadow a type name.
        if !integer(name) {
            identifier(name)?;
        }
        Ok(Self { name, public: private.is_none(), ty, offset: offset.parse()? })
    }

    // Check the complete target before rendering even a pointer field.
    fn target(&self) -> Option<&'a str> {
        super::pointee(self.ty).unwrap_or(self.ty).strip_prefix("crate::").filter(|suffix| !suffix.contains('<'))
    }
}

pub(super) fn field_layout(ty: &str) -> Result<Layout> {
    use crate::bridge::native::word_layout;
    if integer(ty) {
        return word_layout(ty);
    }
    if scalar(ty) {
        return word_layout("usize");
    }
    let (elem, digits) = ty
        .strip_prefix('[')
        .and_then(|t| t.strip_suffix(']'))
        .and_then(|t| t.split_once("; "))
        .context("unsupported C field")?;
    let len = digits.parse::<usize>()?;
    ensure!(integer(elem) && len.to_string() == digits, "invalid fixed C array");
    let word = word_layout(elem)?;
    let bytes = word.size().checked_mul(len).context("C array size overflow")?;
    Ok(Layout::from_size_align(bytes, word.align())?)
}

// Every private generic type must have independent compiler evidence
// in this consumer. Only integers and arrays of integers are payloads.
#[derive(Default)]
struct Wrappers(BTreeMap<String, bool>);

impl Wrappers {
    fn parse(facts: &str) -> Result<Self> {
        let mut wrappers = BTreeMap::new();
        for line in facts.lines().filter(|r| r.starts_with("wrapper\t")) {
            let mut parts = line.split('\t');
            let (Some("wrapper"), Some(path), Some(name), None) =
                (parts.next(), parts.next(), parts.next(), parts.next())
            else {
                anyhow::bail!("malformed private wrapper")
            };
            identifier(name)?;
            let key = if path.is_empty() {
                format!("crate::{name}")
            } else {
                for part in path.split("::") {
                    identifier(part)?;
                }
                format!("crate::{path}::{name}")
            };
            ensure!(wrappers.insert(key, false).is_none(), "duplicate private wrapper");
        }
        Ok(Self(wrappers))
    }

    fn layout(&mut self, field: &Field<'_>, checks: &mut String) -> Result<Layout> {
        let (path, raw) = field.ty.split_once('<').context("invalid wrapper")?;
        let payload = raw.strip_suffix('>').context("incomplete wrapper")?;
        ensure!(!field.public && (integer(payload) || payload.starts_with('[')), "invalid private storage");
        *self.0.get_mut(path).context("missing private wrapper")? = true;
        let layout = field_layout(payload)?;
        ensure!(layout.size() != 0, "empty wrapped field");
        for (op, value) in [("size_of", layout.size()), ("align_of", layout.align())] {
            checks.push_str(&format!("const _: () = assert!(::core::mem::{op}::<{}>() == {value});\n", field.ty));
        }
        Ok(layout)
    }
}

struct Record<'a> {
    name: &'a str,
    size: usize,
    alignment: usize,
    fields: Vec<Field<'a>>,
    non_exhaustive: bool,
    packed: bool,
}

impl<'a> Record<'a> {
    fn parse(row: &'a str) -> Result<Self> {
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["record", _, name, size, alignment, fields, attrs @ ..] = parts.as_slice() else {
            anyhow::bail!("malformed C record")
        };
        let opaque = attrs == ["opaque"];
        let size = size.parse::<usize>()?;
        ensure!(opaque == (size == 0), "zero-sized C storage or invalid marker size");
        let attrs = if opaque { &attrs[1..] } else { attrs };
        let packed = attrs.first() == Some(&"packed");
        let attrs = if packed { &attrs[1..] } else { attrs };
        let non_exhaustive = match attrs {
            [] => false,
            ["non_exhaustive"] => true,
            _ => anyhow::bail!("unknown C record attributes"),
        };
        identifier(name)?;
        let fields = super::elements(fields)?.into_iter().map(Field::parse).collect::<Result<Vec<_>>>()?;
        let mut seen = BTreeSet::new();
        ensure!(fields.iter().all(|f| seen.insert(f.name)), "duplicate C field");
        ensure!(!packed || fields.iter().all(|f| integer(f.ty)), "packed fields require primitive integers");
        Ok(Self { name, size, alignment: alignment.parse()?, fields, non_exhaustive, packed })
    }

    // This layout is a Rust marker, never the definition of the C
    // object. In particular the declaration supplies no C size or alignment.
    fn marker(self) -> Result<(String, Value, Layout)> {
        const TYPE: &str = "::core::marker::PhantomData<(*mut u8, ::core::marker::PhantomPinned)>";
        let [unit, witness] = self.fields.as_slice() else { anyhow::bail!("incomplete opaque marker") };
        ensure!(
            self.alignment == 1
                && !self.packed
                && !self.non_exhaustive
                && unit.ty == "()"
                && witness.ty == TYPE
                && self.fields.iter().all(|f| !f.public && f.offset == 0),
            "invalid opaque marker"
        );
        let name = self.name;
        let a = unit.name;
        let b = witness.name;
        let item = format!(
            "#[derive(Clone, Copy)]\n#[repr(C)]\npub struct {name} {{\n    {a}: (),\n    {b}: {TYPE},\n}}\n\
            const _: () = assert!(::core::mem::size_of::<{name}>() == 0);\n\
            const _: () = assert!(::core::mem::align_of::<{name}>() == 1);\n\
            const _: () = assert!(::core::mem::offset_of!({name}, {a}) == 0);\n\
            const _: () = assert!(::core::mem::offset_of!({name}, {b}) == 0);"
        );
        syn::parse_file(&item)?;
        let layout = json!({
            "opaque_pointee":true, "rust_marker":{"size":0,"alignment":1},
            "private_fields":[a,b],
            "fields":[{"field":a,"type":"()","offset":0},{"field":b,"type":TYPE,"offset":0}]
        });
        Ok((item, layout, Layout::new::<()>()))
    }

    fn render(self, children: &BTreeMap<&str, Layout>, wrappers: &mut Wrappers) -> Result<(String, Value, Layout)> {
        if self.size == 0 {
            return self.marker();
        }
        let Record { name, size, alignment, fields, non_exhaustive, packed } = self;
        let mut record = crate::bridge::native::RecordLayout::new();
        let attr = if non_exhaustive { "#[non_exhaustive]\n" } else { "" };
        let repr = if packed { "C, packed" } else { "C" };
        let mut item = format!("{attr}#[repr({repr})]\npub struct {name} {{\n");
        let mut checks = format!(
            "const _: () = assert!(::core::mem::size_of::<{name}>() == {size});\n\
            const _: () = assert!(::core::mem::align_of::<{name}>() == {alignment});\n"
        );
        let mut private = Vec::new();
        let mut slots = vec![];
        for field in fields {
            let layout = match field.target() {
                Some(child) if super::pointee(field.ty).is_some() => {
                    ensure!(children.contains_key(child), "missing C pointer target");
                    crate::bridge::native::word_layout("usize")?
                }
                Some(child) => {
                    let layout = *children.get(child).context("missing C record layout")?;
                    ensure!(layout.size() != 0, "opaque pointee used as a value");
                    layout
                }
                None if super::callback(field.ty) => {
                    super::check_callback(&mut checks, field.ty);
                    crate::bridge::native::word_layout("usize")?
                }
                None if field.ty.contains('<') => {
                    slots.push(field.name);
                    wrappers.layout(&field, &mut checks)?
                }
                None => field_layout(field.ty)?,
            };
            let layout = if packed { Layout::from_size_align(layout.size(), 1)? } else { layout };
            let Field { name: id, public, ty, offset } = field;
            let vis = if public {
                "pub "
            } else {
                private.push(id);
                ""
            };
            ensure!(record.push(id, ty, layout)? == offset, "C field offset differs for {name}.{id}");
            item.push_str(&format!("    {vis}{id}: {ty},\n"));
            checks.push_str(&format!("const _: () = assert!(::core::mem::offset_of!({name}, {id}) == {offset});\n"));
        }
        item.push('}');
        syn::parse_str::<syn::ItemStruct>(&item)?;
        let (mut manifest, layout) = record.finish()?;
        ensure!(layout.size() == size && layout.align() == alignment, "C layout differs for {name}");
        if packed {
            manifest["packed"] = json!(1);
        }
        if non_exhaustive {
            manifest["non_exhaustive"] = json!(true);
        }
        if !slots.is_empty() {
            manifest["maybe_uninit_fields"] = json!(slots);
        }
        if !private.is_empty() {
            manifest["private_fields"] = json!(private);
        }
        Ok((format!("#[derive(Clone, Copy)]\n{item}\n{}", checks.trim_end()), manifest, layout))
    }
}

pub(super) fn inventory(facts: &str) -> Result<BTreeMap<&str, (String, Value)>> {
    let mut pending =
        facts.lines().filter(|r| r.starts_with("record\t")).map(Record::parse).collect::<Result<Vec<_>>>()?;
    let packed = pending.iter().filter(|r| r.packed).map(|r| r.name).collect::<BTreeSet<_>>();
    ensure!(
        !pending.iter().flat_map(|r| r.fields.iter()).filter_map(Field::target).any(|child| packed.contains(child)),
        "nested packed records require a separate field pass"
    );
    let mut wrappers = Wrappers::parse(facts)?;
    let mut layouts = BTreeMap::new();
    let mut items = BTreeMap::new();
    while !pending.is_empty() {
        let previous = pending.len();
        let mut later = vec![];
        for record in pending {
            if record.fields.iter().filter_map(Field::target).any(|child| !layouts.contains_key(child)) {
                later.push(record);
                continue;
            }
            let name = record.name;
            let (item, manifest, layout) = record.render(&layouts, &mut wrappers)?;
            ensure!(layouts.insert(name, layout).is_none(), "duplicate C record {name}");
            items.insert(name, (item, manifest));
        }
        ensure!(later.len() < previous, "missing or recursive C record in {}", later[0].name);
        pending = later;
    }
    ensure!(wrappers.0.values().all(|used| *used), "unused private wrapper");
    Ok(items)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_layout_requires_exact_integer_offsets_and_an_independent_record() -> Result<()> {
        let row = "record\t\tEntry\t12\t1\ttag:u32:0,u64:u64:4\tpacked";
        let item = inventory(row)?;
        assert_eq!(item["Entry"].1["packed"], 1);
        assert!(item["Entry"].0.contains("repr(C, packed)"));
        for invalid in [
            row.replace(":4\t", ":8\t"),
            row.replace("\t12\t", "\t16\t"),
            row.replace("\t1\t", "\t2\t"),
            row.replace("u64:u64", "u64:*mut u64"),
            row.replace("u64:u64", "u64:[u32; 2]"),
            row.replace("packed", "packed\tpacked"),
            format!("{row}\nrecord\t\tContainer\t12\t1\tchild:crate::Entry:0"),
        ] {
            assert!(inventory(&invalid).is_err(), "{invalid}");
        }
        Ok(())
    }

    #[test]
    fn zero_length_arrays_contribute_alignment_and_preserve_following_offsets() -> Result<()> {
        // Tail and interior zero-sized arrays can both force padding.
        let row =
            "record\t\tView\t16\t8\theader:u8:0,private align:[u64; 0]:8,tag:u16:8,tail:[u32; 0]:12\tnon_exhaustive";
        let data = inventory(row)?;
        let (source, manifest) = &data["View"];
        assert!(source.contains("#[non_exhaustive]"));
        assert_eq!(manifest["non_exhaustive"], true);
        assert_eq!(manifest["fields"][1]["offset"], 8);
        assert_eq!(manifest["fields"][2]["offset"], 8);
        assert_eq!(manifest["fields"][3]["offset"], 12);
        for bad in [
            row.replace("tag:u16:8", "tag:u16:10"),
            row.replace("u64; 0]:8", "u64; 0]:1"),
            row.replace("u64; 0", "u64; 00"),
            row.replace("u32; 0]:12", "u32; 0]:10"),
            row.replace("non_exhaustive", "packed"),
            format!("{row}\tnon_exhaustive"),
            "record\t\tEmpty\t0\t8\talign:[u64; 0]:0".into(),
        ] {
            assert!(inventory(&bad).is_err(), "{bad}");
        }
        Ok(())
    }

    #[test]
    fn private_storage_needs_matching_evidence_and_exact_layout() -> Result<()> {
        let wrapper = "wrapper\tbuf::nested\tSlot";
        let record = "record\t\tBuffer\t16\t4\tprivate word:crate::buf::nested::Slot<i32>:0,private tail:crate::buf::nested::Slot<[u16; 5]>:4";
        let both = format!("{wrapper}\n{record}");
        let items = inventory(&both)?;
        assert_eq!(items["Buffer"].1["maybe_uninit_fields"], json!(["word", "tail"]));
        assert!(items["Buffer"].0.contains("align_of::<crate::buf::nested::Slot<[u16; 5]>>() == 2"));
        for bad in [
            wrapper.to_owned(),
            record.to_owned(),
            format!("{both}\n{wrapper}"),
            both.replace("wrapper\tbuf", "wrapper\tother"),
            both.replace("private tail", "tail"),
            both.replace("<i32>", "<*mut u8>"),
            both.replace("<i32>", "<crate::Buffer>"),
            both.replace("<i32>", "<crate::buf::nested::Slot<i32>>"),
            both.replace("u16; 5", "u16; 05"),
            both.replace("u16; 5", "u16; 9"),
            both.replace("]>:4", "]>:6"),
            both.replace("\t16\t4", "\t16\t8"),
            both.replace("nested", "bad()"),
            both.replace("Slot", "u32"),
        ] {
            assert!(inventory(&bad).is_err(), "{bad}");
        }
        Ok(())
    }

    #[test]
    fn pointer_fields_require_complete_acyclic_targets() -> Result<()> {
        let child = "record\t\tLeaf\t16\t8\tkey:u64:0,value:u8:8";
        let parent = "record\t\tView\t24\t8\tsize:u32:0,data:*const crate::Leaf:8,other:*mut *const crate::Leaf:16";
        let rows = format!("{parent}\n{child}");
        let parsed = inventory(&rows)?;
        let (code, layout) = &parsed["View"];
        assert!(code.contains("data: *const crate::Leaf,"));
        assert_eq!(layout["fields"][2]["type"], "*mut *const crate::Leaf");
        assert_eq!(layout["fields"][2]["offset"], 16);
        for invalid in [
            parent.to_owned(),
            rows.replace("View\t24\t8", "View\t32\t8"),
            rows.replace("data:*const crate::Leaf:8", "data:*const crate::Leaf:4"),
            rows.replace("value:u8:8", "value:*const crate::View:8"),
            rows.replace("data:*const crate::Leaf", "data:*mut crate::View"),
            rows.replace("other:*mut *const crate::Leaf", "other:*mut crate::Missing"),
            rows.replace("data:*const crate::Leaf", "data:*const crate::Leaf<T>"),
        ] {
            assert!(inventory(&invalid).is_err(), "unexpected pointer inventory: {invalid}");
        }
        Ok(())
    }

    #[test]
    fn records_bind_child_offsets_visibility_and_alignment() -> Result<()> {
        let leaf = "record\tdata\tLeaf\t8\t4\tprivate tag:u8:0,value:i32:4";
        let parent = "record\t\tPair\t24\t8\tkey:u64:0,first:crate::Leaf:8,private next:crate::Leaf:16";
        let both = format!("{parent}\n{leaf}");
        let a = inventory(&both)?;
        assert_eq!(a, inventory(&format!("{leaf}\n{parent}"))?);
        assert_eq!(a["Leaf"].1["private_fields"], json!(["tag"]));
        assert!(a["Leaf"].0.contains("\n    tag: u8,"));
        assert!(a["Pair"].0.contains("pub first: crate::Leaf,"));
        assert_eq!(a["Pair"].1["fields"][2], json!({"field":"next","type":"crate::Leaf","offset":16}));
        for bad in [
            parent.to_owned(),
            format!("{leaf}\n{leaf}"),
            format!("{parent}\n{}", leaf.replace("i32:4", "i32:3")),
            format!("{parent}\n{}", leaf.replace("i32:4", "u16:2")),
            format!("{leaf}\n{}", parent.replace("Leaf:16", "Leaf:12")),
            format!("{leaf}\n{}", parent.replace("private next", "private first")),
            format!("{leaf}\n{}", parent.replace("private next", "pub(crate) next")),
            format!("{leaf}\n{}", parent.replace("crate::Leaf", "crate::Pair")),
            format!("{parent}\n{}", leaf.replace("value:i32", "value:crate::Pair")),
        ] {
            assert!(inventory(&bad).is_err(), "{bad}");
        }
        Ok(())
    }
}

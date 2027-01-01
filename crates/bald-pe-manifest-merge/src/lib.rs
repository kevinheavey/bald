//! `/MANIFESTINPUT` merging without the SDK's `mt.exe`.
//!
//! Running `mt.exe` costs about 10 ms a link (Ninja's, ripgrep's, uv's and
//! CMake's links pass a manifest), more than some whole links. This merges
//! what `mt.exe` merges the same way: a container that may appear once
//! (`trustInfo`, `application`, `windowsSettings`, `compatibility` and the
//! like) is merged with its namesake, an element equal to one already there
//! is dropped, and anything new is appended. A merge whose outcome is not
//! certain from that (differing values of one attribute or setting, two
//! different `dependency` elements, XML outside the subset `xml` reads)
//! returns `None`, and the caller runs `mt.exe`, whose diagnostics stand.
//!
//! The result means what `mt.exe`'s does, not byte for byte: namespaces are
//! written as default declarations where they change, with no prefixes.
mod xml;

use bald_failure::Failure;
use std::collections::{HashMap, HashSet};
use xml::Element;

const ASSEMBLY: &str = "urn:schemas-microsoft-com:asm.v1";

/// Elements a manifest holds once per parent: merged with their namesake.
const SINGLE: &[&str] = &[
    "assembly",
    "trustInfo",
    "security",
    "requestedPrivileges",
    "requestedExecutionLevel",
    "application",
    "windowsSettings",
    "compatibility",
];

/// Elements that repeat with different values: appended beside namesakes.
const REPEATED: &[&str] = &["supportedOS", "maxversiontested"];

/// `documents` (the generated manifest first, then each distinct
/// `/MANIFESTINPUT`) merged into one, or `None` for `mt.exe` to merge.
pub fn merge(documents: &[&[u8]]) -> Option<Vec<u8>> {
    let (first, rest) = documents.split_first()?;
    let mut merged = xml::parse(first)?;
    if (merged.namespace.as_str(), merged.name.as_str()) != (ASSEMBLY, "assembly") {
        return None;
    }
    for document in rest {
        let root = xml::parse(document)?;
        if (root.namespace.as_str(), root.name.as_str()) != (ASSEMBLY, "assembly") {
            return None;
        }
        merge_into(&mut merged, root).ok()?;
    }
    let mut out = String::from("<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?>");
    write(&mut out, &merged, None);
    Some(out.into_bytes())
}

fn merge_into(into: &mut Element, from: Element) -> Result<(), Failure> {
    for (name, value) in from.attributes {
        match into.attributes.iter().find(|(existing, _)| *existing == name) {
            Some((_, existing)) if *existing != value => return Err(Failure::Malformed),
            Some(_) => {}
            None => into.attributes.push((name, value)),
        }
    }
    match (&into.text, from.text) {
        (Some(existing), Some(text)) if *existing != text => return Err(Failure::Malformed),
        (None, Some(text)) if into.children.is_empty() => into.text = Some(text),
        (None, Some(_)) => return Err(Failure::Malformed),
        _ => {}
    }
    let mut siblings = None;
    for child in from.children {
        if into.text.is_some() {
            return Err(Failure::Malformed);
        }
        if into.children.len() > SCANNED && siblings.is_none() {
            siblings = Some(Siblings::of(&into.children));
        }
        let (present, namesake) = match &siblings {
            Some(siblings) => siblings.find(&into.children, &child),
            None => (
                into.children.iter().any(|existing| same(existing, &child)),
                into.children.iter().position(|existing| namesakes(existing, &child)),
            ),
        };
        if present {
            continue;
        }
        match namesake {
            Some(at) if SINGLE.contains(&child.name.as_str()) => merge_into(&mut into.children[at], child)?,
            Some(_) if !REPEATED.contains(&child.name.as_str()) => return Err(Failure::Malformed),
            _ => {
                if let Some(siblings) = &mut siblings {
                    siblings.add(into.children.len(), &child);
                }
                into.children.push(child);
            }
        }
    }
    Ok(())
}

/// How many children are compared one by one with each to merge.
const SCANNED: usize = 32;

/// An index of an element's children.
#[derive(Default)]
struct Siblings {
    /// The first child of each name, the only one of them merged into.
    first: HashMap<(String, String), usize>,
    /// The others, each as `canonical`.
    others: HashSet<Element>,
}

impl Siblings {
    fn of(children: &[Element]) -> Self {
        let mut siblings = Self::default();
        for (at, child) in children.iter().enumerate() {
            siblings.add(at, child);
        }
        siblings
    }

    fn key(element: &Element) -> (String, String) {
        (namespace(&element.namespace).to_owned(), element.name.clone())
    }

    fn add(&mut self, at: usize, child: &Element) {
        if *self.first.entry(Self::key(child)).or_insert(at) != at {
            self.others.insert(canonical(child));
        }
    }

    /// Whether a child is the `same` as `wanted`, and its first namesake.
    fn find(&self, children: &[Element], wanted: &Element) -> (bool, Option<usize>) {
        let Some(&first) = self.first.get(&Self::key(wanted)) else { return (false, None) };
        (same(&children[first], wanted) || self.others.contains(&canonical(wanted)), Some(first))
    }
}

/// An element equal to that of every element `same` as it.
fn canonical(element: &Element) -> Element {
    let mut attributes = element.attributes.clone();
    attributes.sort_unstable();
    Element {
        namespace: namespace(&element.namespace).to_owned(),
        name: element.name.clone(),
        attributes,
        children: element.children.iter().map(canonical).collect(),
        text: element.text.clone(),
    }
}

const ASSEMBLY_VERSIONS: &[&str] = &[ASSEMBLY, "urn:schemas-microsoft-com:asm.v2", "urn:schemas-microsoft-com:asm.v3"];

fn namesakes(a: &Element, b: &Element) -> bool {
    same_namespace(&a.namespace, &b.namespace) && a.name == b.name
}

/// `mt.exe` and LLVM's merger read the assembly schema's versions as one
/// namespace: a `trustInfo` in asm.v2 (Visual Studio's `app.manifest`) or
/// inheriting asm.v1 is the generated asm.v3 one's namesake. Kept apart,
/// the image would hold two `trustInfo`s, which Windows refuses.
fn same_namespace(a: &str, b: &str) -> bool {
    a == b || namespace(a) == namespace(b)
}

/// One name for all of an element's equal namespaces.
fn namespace(uri: &str) -> &str {
    if ASSEMBLY_VERSIONS.contains(&uri) { ASSEMBLY } else { uri }
}

/// Equal as XML: attribute order does not count.
fn same(a: &Element, b: &Element) -> bool {
    namesakes(a, b)
        && a.text == b.text
        && a.attributes.len() == b.attributes.len()
        && a.attributes.iter().all(|attribute| b.attributes.contains(attribute))
        && a.children.len() == b.children.len()
        && a.children.iter().zip(&b.children).all(|(a, b)| same(a, b))
}

fn write(out: &mut String, element: &Element, parent: Option<&str>) {
    out.push('<');
    out.push_str(&element.name);
    if parent != Some(element.namespace.as_str()) {
        out.push_str(" xmlns=\"");
        escape(out, &element.namespace);
        out.push('"');
    }
    for (name, value) in &element.attributes {
        out.push(' ');
        out.push_str(name);
        out.push_str("=\"");
        escape(out, value);
        out.push('"');
    }
    if element.children.is_empty() && element.text.is_none() {
        out.push_str("/>");
        return;
    }
    out.push('>');
    if let Some(text) = &element.text {
        escape(out, text);
    }
    for child in &element.children {
        write(out, child, Some(&element.namespace));
    }
    out.push_str("</");
    out.push_str(&element.name);
    out.push('>');
}

fn escape(out: &mut String, text: &str) {
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\t' => out.push_str("&#9;"),
            '\n' => out.push_str("&#10;"),
            '\r' => out.push_str("&#13;"),
            c => out.push(c),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::merge;

    const GENERATED: &str = "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?><assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\"><trustInfo xmlns=\"urn:schemas-microsoft-com:asm.v3\"><security><requestedPrivileges><requestedExecutionLevel level='asInvoker' uiAccess='false'/></requestedPrivileges></security></trustInfo></assembly>";
    const TRUST: &str = "<trustInfo xmlns=\"urn:schemas-microsoft-com:asm.v3\"><security><requestedPrivileges><requestedExecutionLevel level=\"asInvoker\" uiAccess=\"false\"/></requestedPrivileges></security></trustInfo>";

    fn merged(inputs: &[&str]) -> Option<String> {
        let documents: Vec<&[u8]> =
            std::iter::once(GENERATED).chain(inputs.iter().copied()).map(str::as_bytes).collect();
        merge(&documents).map(|bytes| String::from_utf8(bytes).unwrap())
    }

    fn assembly(body: &str) -> String {
        format!(
            "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?><assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\">{TRUST}{body}</assembly>"
        )
    }

    /// Merging past the size that is indexed gives what merging in small
    /// steps does: equal elements once, the rest in their order.
    #[test]
    fn many_repeated_elements_merge_once_in_order() {
        let compatibility = |ids: &mut dyn Iterator<Item = String>| {
            let ids: String = ids.map(|id| format!("<supportedOS {id}/>")).collect();
            assembly(&format!(
                "<compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application>{ids}</application></compatibility>"
            ))
        };
        let id = |i: usize| format!("Id=\"{i}\" b=\"{}\"", i % 3);
        let swapped = |i: usize| format!("b=\"{}\" Id=\"{i}\"", i % 3);
        const N: usize = 60_000;
        let a = compatibility(&mut (0..N).map(id));
        let b = compatibility(&mut (N / 2..N + N / 2).rev().flat_map(|i| [swapped(i), id(i)]));
        let expected = compatibility(&mut (0..N).map(id).chain((N..N + N / 2).rev().map(swapped)));
        assert!(merged(&[&a, &b]).unwrap() == expected);
    }

    /// An element merged into stops being equal to what it was, and becomes
    /// equal to others, however many siblings it has.
    #[test]
    fn merged_elements_compare_as_they_are_now() {
        let setting = |name: &str| format!("<windowsSettings><{name}>true</{name}></windowsSettings>");
        for fill in [0, 100] {
            let systems =
                |from: usize| -> String { (from..from + fill).map(|i| format!("<supportedOS Id=\"{i}\"/>")).collect() };
            let of = |body: String| {
                assembly(&format!("<application xmlns=\"urn:schemas-microsoft-com:asm.v3\">{body}</application>"))
            };
            let first = of(systems(0) + &setting("a"));
            let second = of(setting("b") + &setting("a") + &systems(fill / 2) + &setting("b"));
            let both = "<windowsSettings><a>true</a><b>true</b></windowsSettings>";
            let expected = of(systems(0) + both + &systems(fill)[..systems(fill).len() / 2]);
            assert_eq!(merged(&[&first, &second]).unwrap(), expected);
        }
    }

    /// Nesting is bounded, as libxml2 bounds it, rather than recursing until
    /// the stack overflows.
    #[test]
    fn deep_nesting_is_refused_without_overflowing_the_stack() {
        let nested = |depth| format!("{}{}", "<a>".repeat(depth), "</a>".repeat(depth));
        assert!(merged(&[&assembly(&nested(200))]).is_some());
        assert!(merged(&[&assembly(&nested(100_000))]).is_none());
    }

    /// An encoding value's quote is `"` or `'`: another character, even one
    /// of several bytes, makes no declaration to read.
    #[test]
    fn an_encoding_quoted_otherwise_is_refused() {
        let declared = |quoted: &str| {
            format!("<?xml version=\"1.0\" encoding={quoted}?><assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\"/>")
        };
        assert!(merged(&[&declared("'utf-8'")]).is_some());
        assert!(merged(&[&declared("\u{feff}UTF-8\u{feff}")]).is_none());
        assert!(merged(&[&declared("`UTF-8`")]).is_none());
    }

    /// ripgrep's: two `application`s and prefixed elements, with comments.
    #[test]
    fn prefixed_applications_merge_into_one_window_settings() {
        let input = r#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
<!-- comment -->
<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0" xmlns:asmv3="urn:schemas-microsoft-com:asm.v3">
    <asmv3:application>
        <asmv3:windowsSettings xmlns="http://schemas.microsoft.com/SMI/2019/WindowsSettings">
            <activeCodePage>UTF-8</activeCodePage>
        </asmv3:windowsSettings>
    </asmv3:application>
    <!-- another -->
    <asmv3:application>
        <asmv3:windowsSettings xmlns:ws2="http://schemas.microsoft.com/SMI/2016/WindowsSettings">
            <ws2:longPathAware>true</ws2:longPathAware>
        </asmv3:windowsSettings>
    </asmv3:application>
</assembly>
"#;
        assert_eq!(
            merged(&[input]).unwrap(),
            assembly(
                "<application xmlns=\"urn:schemas-microsoft-com:asm.v3\"><windowsSettings>\
                 <activeCodePage xmlns=\"http://schemas.microsoft.com/SMI/2019/WindowsSettings\">UTF-8</activeCodePage>\
                 <longPathAware xmlns=\"http://schemas.microsoft.com/SMI/2016/WindowsSettings\">true</longPathAware>\
                 </windowsSettings></application>"
            )
        );
    }

    /// uv's: a BOM, an equal `trustInfo`, and an identity of its own.
    #[test]
    fn an_equal_trust_info_merges_and_new_elements_append() {
        let input = "\u{feff}<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?>\n<assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" xmlns:asmv3=\"urn:schemas-microsoft-com:asm.v3\" manifestVersion=\"1.0\"><assemblyIdentity name=\"uv\" type=\"win32\" version=\"0.13.13.0\"></assemblyIdentity><compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application><supportedOS Id=\"{a}\"></supportedOS><supportedOS Id=\"{b}\"></supportedOS></application></compatibility><asmv3:trustInfo><asmv3:security><asmv3:requestedPrivileges><asmv3:requestedExecutionLevel level=\"asInvoker\" uiAccess=\"false\"></asmv3:requestedExecutionLevel></asmv3:requestedPrivileges></asmv3:security></asmv3:trustInfo></assembly>";
        assert_eq!(
            merged(&[input]).unwrap(),
            assembly(
                "<assemblyIdentity name=\"uv\" type=\"win32\" version=\"0.13.13.0\"/>\
                 <compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application>\
                 <supportedOS Id=\"{a}\"/><supportedOS Id=\"{b}\"/></application></compatibility>"
            )
        );
    }

    #[test]
    fn repeated_settings_and_supported_systems_merge_once() {
        let input = "<assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\"><compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application><supportedOS Id=\"{a}\"/></application></compatibility></assembly>";
        let other = "<assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\"><compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application><supportedOS Id=\"{a}\"/><supportedOS Id=\"{b}\"/></application></compatibility></assembly>";
        assert_eq!(
            merged(&[input, other]).unwrap(),
            assembly(
                "<compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application>\
                 <supportedOS Id=\"{a}\"/><supportedOS Id=\"{b}\"/></application></compatibility>"
            )
        );
    }

    /// `mt.exe` reports these ("Values of attribute "level" not equal"), or
    /// their outcome is not certain: it merges them.
    #[test]
    fn conflicts_and_unread_xml_are_left_to_the_sdk_tool() {
        let level = assembly("").replace(TRUST, &TRUST.replace("asInvoker", "requireAdministrator"));
        let ws = "<application xmlns=\"urn:schemas-microsoft-com:asm.v3\"><windowsSettings><dpiAware xmlns=\"http://schemas.microsoft.com/SMI/2005/WindowsSettings\">VALUE</dpiAware></windowsSettings></application>";
        let dependency = |name: &str| {
            format!(
                "<dependency><dependentAssembly><assemblyIdentity type=\"win32\" name=\"{name}\"/></dependentAssembly></dependency>"
            )
        };
        for inputs in [
            vec![level],
            vec![assembly(&ws.replace("VALUE", "true")), assembly(&ws.replace("VALUE", "false"))],
            vec![assembly(&dependency("A")), assembly(&dependency("B"))],
            vec!["<assembly manifestVersion=\"1.0\" xmlns:asmv2=\"urn:schemas-microsoft-com:asm.v2\"/>".to_owned()],
            vec![assembly("<file name=\"a\"><![CDATA[x]]></file>")],
            vec![assembly("<x:file name=\"a\"/>")],
            vec![assembly("<file name=\"a\" asmv2:size=\"1\" xmlns:asmv2=\"urn:schemas-microsoft-com:asm.v2\"/>")],
            vec![assembly("<file name=\"a\">")],
            vec![
                "<?xml version=\"1.0\" encoding=\"UTF-16\"?><assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\"/>"
                    .to_owned(),
            ],
        ] {
            let inputs: Vec<&str> = inputs.iter().map(String::as_str).collect();
            assert_eq!(merged(&inputs), None, "{inputs:?}");
        }
        // The same dependency twice is one dependency.
        let one = assembly(&dependency("A"));
        assert_eq!(merged(&[&one, &one]).unwrap(), one);
    }

    /// Visual Studio's `app.manifest` puts `trustInfo` in asm.v2; one that
    /// inherits asm.v1 is the same element too. Each merges with the
    /// generated asm.v3 `trustInfo` rather than adding a second one, and a
    /// differing level is a conflict for the SDK tool to report.
    #[test]
    fn trust_info_in_other_assembly_schema_versions_merges_with_the_generated_one() {
        let trust = |namespace: &str, level: &str| {
            format!(
                "<assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\"><trustInfo{namespace}><security><requestedPrivileges><requestedExecutionLevel level=\"{level}\" uiAccess=\"false\"/></requestedPrivileges></security></trustInfo></assembly>"
            )
        };
        for namespace in ["", " xmlns=\"urn:schemas-microsoft-com:asm.v2\""] {
            assert_eq!(merged(&[&trust(namespace, "asInvoker")]).unwrap(), assembly(""), "{namespace}");
            assert_eq!(merged(&[&trust(namespace, "requireAdministrator")]), None, "{namespace}");
        }
    }

    #[test]
    fn values_round_trip_escaped() {
        let input = assembly("<description>a &amp; b &lt;c&gt; &#x3b2;</description><file name=\"q&quot;'\"/>");
        let output = merged(&[&input]).unwrap();
        assert!(output.contains("<description>a &amp; b &lt;c&gt; \u{3b2}</description>"), "{output}");
        assert!(output.contains("<file name=\"q&quot;'\"/>"), "{output}");
    }
}

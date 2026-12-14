fn merge_into(into: &mut Element, from: Element) -> Option<()> {
    for (name, value) in from.attributes {
        match into.attributes.iter().find(|(existing, _)| *existing == name) {
            Some((_, existing)) if *existing != value => return None,
            Some(_) => {}
            None => into.attributes.push((name, value)),
        }
    }
    match (&into.text, from.text) {
        (Some(existing), Some(text)) if *existing != text => return None,
        (None, Some(text)) if into.children.is_empty() => into.text = Some(text),
        (None, Some(_)) => return None,
        _ => {}
    }
    for child in from.children {
        if into.text.is_some() {
            return None;
        }
        if into.children.iter().any(|existing| same(existing, &child)) {
            continue;
        }
        let namesake = into
            .children
            .iter_mut()
            .find(|existing| same_namespace(&existing.namespace, &child.namespace) && existing.name == child.name);
        match namesake {
            Some(existing) if SINGLE.contains(&child.name.as_str()) => merge_into(existing, child)?,
            Some(_) if !REPEATED.contains(&child.name.as_str()) => return None,
            _ => into.children.push(child),
        }
    }
    Some(())
}

const ASSEMBLY_VERSIONS: &[&str] = &[ASSEMBLY, "urn:schemas-microsoft-com:asm.v2", "urn:schemas-microsoft-com:asm.v3"];

/// `mt.exe` and LLVM's merger read the assembly schema's versions as one
/// namespace: a `trustInfo` in asm.v2 (Visual Studio's `app.manifest`) or
/// inheriting asm.v1 is the generated asm.v3 one's namesake. Kept apart,
/// the image would hold two `trustInfo`s, which Windows refuses.
fn same_namespace(a: &str, b: &str) -> bool {
    a == b || (ASSEMBLY_VERSIONS.contains(&a) && ASSEMBLY_VERSIONS.contains(&b))
}

/// Equal as XML: attribute order does not count.
fn same(a: &Element, b: &Element) -> bool {
    same_namespace(&a.namespace, &b.namespace)
        && a.name == b.name
        && a.text == b.text
        && a.attributes.len() == b.attributes.len()
        && a.attributes.iter().all(|attribute| b.attributes.contains(attribute))
        && a.children.len() == b.children.len()
        && a.children.iter().zip(&b.children).all(|(a, b)| same(a, b))
}

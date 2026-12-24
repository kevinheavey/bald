use bald_symbol_pattern::Pattern;
use bald_version_script::{ExportVersion, VersionScript};

/// `classify_versioned` by trying every pattern in turn.
fn by_scan(script: &VersionScript, name: &[u8], version: &[u8], default: bool) -> Option<Option<ExportVersion>> {
    let index = script.node_named(version)?;
    let node = &script.nodes()[index];
    let lld = script.lld();
    let demangled = (if lld { bald_demangle::llvm(name) } else { bald_demangle::gnu(name) })
        .map_or_else(|| name.to_vec(), String::into_bytes);
    let any = |node: &bald_version_script::VersionNode, local, pick: &dyn Fn(&Pattern) -> bool| {
        node.patterns(false, local).iter().any(|p| pick(p) && p.matches(name))
            || node.patterns(true, local).iter().any(|p| pick(p) && p.matches(&demangled))
    };
    let exact = |p: &Pattern| !p.is_wildcard();
    let star = |p: &Pattern| matches!(p, Pattern::Any);
    let glob = |p: &Pattern| p.is_wildcard() && !matches!(p, Pattern::Any);
    let exported = Some(ExportVersion::Node(index));
    if lld && default {
        return Some(exported.filter(|_| !script.nodes().iter().any(|node| any(node, true, &exact))));
    }
    let steps: &[&dyn Fn(&Pattern) -> bool] = if lld { &[&exact, &glob, &star] } else { &[&exact, &|_| true] };
    for pick in steps {
        if any(node, false, pick) {
            return Some(exported);
        }
        if any(node, true, pick) {
            return Some(None);
        }
    }
    Some(exported)
}

#[test]
fn versioned_names_classify_as_a_scan_of_their_node() {
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
        (state >> 16) as usize % below
    };
    let plain = ["f", "g", "_Z1fv", "_Z1gi", "h", "f*", "*v", "_Z?g*", "*", "g?"];
    let cpp = ["\"f()\"", "\"g(int)\"", "f*", "g*", "\"h\"", "h", "*", "*()"];
    let names = ["f", "g", "h", "_Z1fv", "_Z1gi", "gg", "other"];
    let mut checked = 0;
    for round in 0..600 {
        let lld = round % 2 == 0;
        let mut text = String::new();
        for node in 0..1 + random(3) {
            text += &format!("V{node} {{ ");
            for scope in ["global", "local"] {
                text += &format!("{scope}: ");
                // Past 32 patterns a node answers from an index of its own.
                for i in 0..random(2) * 40 {
                    text += &format!("{scope}{node}_{i}; ");
                }
                for _ in 0..random(4) {
                    text += &format!("{}; ", plain[random(plain.len())]);
                }
                if random(2) == 0 {
                    text += &format!("extern \"C++\" {{ {}; {}; }}; ", cpp[random(cpp.len())], cpp[random(cpp.len())]);
                }
            }
            text += "};\n";
        }
        // GNU refuses a name that is global in one node and local in another.
        let Ok(mut script) = VersionScript::parse_with(&text, lld) else { continue };
        checked += 1;
        if random(3) == 0 {
            script = script.with_default_version("D");
        }
        for name in names {
            for version in ["V0", "V1", "V2", "D"] {
                for default in [false, true] {
                    let (name, version) = (name.as_bytes(), version.as_bytes());
                    assert_eq!(
                        script.classify_versioned(name, version, default),
                        by_scan(&script, name, version, default),
                        "{text}\n{} {} {default}",
                        name.escape_ascii(),
                        version.escape_ascii()
                    );
                }
            }
        }
    }
    assert!(checked > 300, "{checked}");
}

#[test]
fn many_versioned_names_in_two_nodes_are_not_scanned() {
    let count = 200_000;
    let names: String = (0..count).map(|i| format!("name{i};")).collect();
    let script =
        VersionScript::parse(&format!("V1 {{ global: {names} }}; V2 {{ global: {names} local: *; }} V1;")).unwrap();
    for i in 0..count {
        let name = format!("name{i}");
        assert_eq!(script.classify_versioned(name.as_bytes(), b"V2", true), Some(Some(ExportVersion::Node(1))));
    }
    assert_eq!(script.classify_versioned(b"name", b"V2", true), Some(None));
}

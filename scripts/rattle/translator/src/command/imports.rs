//! Split a private import using rustc's resolved leaf order in both
//! configurations. A standard type imported under an alias keeps that
//! alias. An identically spelled item in another module stays there.
use anyhow::{Context, Result, bail, ensure};
use syn::{ItemUse, UseTree};

struct Group<'a> {
    roles: std::slice::Iter<'a, String>,
    moved: Vec<String>,
}

impl Group<'_> {
    fn keep(&mut self, tree: &UseTree, prefix: &mut Vec<String>) -> Result<Option<String>> {
        let (name, rename) = match tree {
            UseTree::Group(group) => {
                let mut kept = Vec::new();
                for item in &group.items {
                    if let Some(child) = self.keep(item, prefix)? {
                        kept.push(child);
                    }
                }
                return Ok((!kept.is_empty()).then(|| format!("{{{}}}", kept.join(", "))));
            }
            UseTree::Path(path) => {
                prefix.push(path.ident.to_string());
                let kept = self.keep(&path.tree, prefix)?;
                prefix.pop();
                return Ok(kept.map(|s| format!("{}::{s}", path.ident)));
            }
            UseTree::Name(leaf) => (&leaf.ident, None),
            UseTree::Rename(leaf) => (&leaf.ident, Some(&leaf.rename)),
            UseTree::Glob(_) => bail!("unsupported std::process::Command wildcard in mixed import"),
        };
        let text = rename.map_or_else(|| name.to_string(), |alias| format!("{name} as {alias}"));
        let role = self.roles.next().context("missing resolution for grouped process import")?;
        let path = prefix.join("::");
        if role == "-" {
            // Don't silently leave a process handle in a mixed import.
            if path == "std::os::unix::process"
                || (path == "std::process"
                    && matches!(name.to_string().as_str(), "Child" | "Output" | "ExitStatus" | "Stdio" | "Command"))
            {
                bail!("unsupported std::process::Command group with an untracked process type");
            }
            return Ok(Some(text));
        }
        let module = match role.as_str() {
            "Command" | "Stdio" | "Output" | "ExitStatus" | "Child" => "std::process",
            "CommandExt" | "ExitStatusExt" => "std::os::unix::process",
            _ => bail!("unknown grouped process role {role}"),
        };
        ensure!(path == module && name == role.as_str(), "expected the resolved {module}::{role} import");
        self.moved.push(text);
        Ok(None)
    }
}

// Prefer line breaks around the outer groups. The generated tree contains
// only paths, braces and aliases. There are no comments, literals or
// macros whose contents could be changed by adding whitespace.
fn layout(original: &str, mut tree: String, rest: &str) -> Result<String> {
    let inline = !rest.split('\n').next().unwrap_or("").trim().is_empty();
    let Some((head, end)) = original.rsplit_once('\n') else {
        if inline {
            if tree.len() > original.len() {
                tree = tree.replace(", ", ",");
            }
            ensure!(tree.len() <= original.len(), "grouped process import would move following source");
            tree.insert_str(tree.len() - 1, &" ".repeat(original.len() - tree.len()));
        }
        return Ok(tree);
    };
    let tail = if end.len() >= 2 { "};" } else { ";" };
    let body = tree.strip_suffix(tail).context("unexpected import suffix")?;
    let indent = &end[..end.len() - end.trim_start().len()];
    let mut breaks = Vec::new();
    let mut depth = 0;
    for (i, ch) in body.bytes().enumerate() {
        match ch {
            b'{' => {
                breaks.push((depth, i + 1, depth + 1));
                depth += 1;
            }
            b'}' => {
                depth -= 1;
                breaks.push((depth, i, depth));
            }
            b',' => breaks.push((depth - 1, i + 1, depth)),
            _ => {}
        }
    }
    let count = head.matches('\n').count();
    breaks.sort_unstable();
    breaks.truncate(count);
    breaks.sort_unstable_by_key(|b| b.1);
    let mut text = String::new();
    let mut from = 0;
    for &(_, at, level) in &breaks {
        text.push_str(body[from..at].trim_start());
        text.push('\n');
        text.push_str(indent);
        text.push_str(&"    ".repeat(level));
        from = at;
    }
    text.push_str(body[from..].trim_start());
    text.push_str(&"\n".repeat(count + 1 - breaks.len()));
    text.push_str(&" ".repeat(end.len() - tail.len()));
    text.push_str(tail);
    Ok(text)
}

pub(super) fn rewrite(original: &str, roles: &[String], rest: &str) -> Result<String> {
    ensure!(!original.contains('/') && original.is_ascii(), "comments or non-ASCII in grouped process import");
    let item: ItemUse = syn::parse_str(original).context("expected source use item")?;
    ensure!(
        item.attrs.is_empty() && matches!(item.vis, syn::Visibility::Inherited),
        "expected a private grouped process import"
    );
    let mut group = Group { roles: roles.iter(), moved: Vec::new() };
    let kept = group.keep(&item.tree, &mut Vec::new())?;
    ensure!(group.roles.next().is_none() && !group.moved.is_empty(), "inconsistent process import resolutions");
    let moved = format!("rt_command::{{{}}}", group.moved.join(", "));
    let new = if let Some(kept) = kept {
        // A use tree has one leading qualifier. A relative group is safe
        // because the facade check rejects collisions with this crate name.
        let leading = if item.leading_colon.is_some() { "::" } else { "" };
        format!("use {leading}{{{kept}, {moved}}};")
    } else {
        format!("use ::{moved};")
    };
    let new = layout(original, new, rest)?;
    syn::parse_str::<ItemUse>(&new)?;
    Ok(new)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn split(source: &str, roles: &str, next: &str) -> Result<String> {
        rewrite(source, &roles.split(',').map(String::from).collect::<Vec<_>>(), next)
    }

    #[test]
    fn keep_unrelated_names_and_columns() -> Result<()> {
        let original = "use {\n    own::Command as View,\n    std::process::Command as Job,\n};";
        let new = split(original, "-,Command", "fn same_line() {}")?;
        assert!(new.contains("own::Command as View"), "{new}");
        assert!(new.contains("Command as Job"), "{new}");
        assert_eq!(original.lines().count(), new.lines().count());
        assert_eq!(original.lines().last().unwrap().len(), new.lines().last().unwrap().len());
        let only = split("use std::{process::{Command,Stdio}};", "Command,Stdio", "\n")?;
        assert!(only.contains("::rt_command::{Command, Stdio}"));
        let nested = "use std::{\n    io,\n    process::{Command, Stdio},\n};";
        let fixed = split(nested, "-,Command,Stdio", " fn same_line() {}")?;
        assert_eq!(fixed, "use {\n    std::{io},\n    rt_command::{Command, Stdio}\n};");
        let inline = "use std::{os::unix::process::CommandExt as _};";
        let shortened = split(inline, "CommandExt", " fn same_line() {}")?;
        assert_eq!(inline.len(), shortened.len());
        assert!(shortened.starts_with("use ::rt_command::{CommandExt as _}"));
        Ok(())
    }

    #[test]
    fn refuse_wrong_leaf_evidence_comments_and_location_changes() {
        let source = "use std::{io,process::Command};";
        for roles in ["Command,-", "-", "-,-", "-,Command,Stdio", "-,Output", "-,unknown"] {
            assert!(split(source, roles, "\n").is_err(), "{roles}");
        }
        assert!(split(source, "-,Command", " fn after(){}").is_err());
        for s in [
            "pub use std::{io,process::Command};",
            "use std::{io::*,process::Command};",
            "use std::{io, /* keep */ process::Command};",
            "use {std::process::Command as A,own::Command as B};",
        ] {
            assert!(split(s, "-,Command", "\n").is_err(), "{s}");
        }
    }
}

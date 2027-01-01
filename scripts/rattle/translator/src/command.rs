//! Keep the OS command builder in the host's std. Rattle's Rust ABI
//! supports byte slices and opaque handles, but not OsStr or a returned
//! mutable reference. The Rattle methods return their original receiver.
use crate::{
    graph::{Package, ident},
    reports::digest_bytes,
    resolve::Resolver,
    storage::at,
    support,
    test_scope::modules,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

pub const NAME: &str = "rt_command";
pub(crate) mod provider;
pub const MANIFEST: &str = "command-dependency.json";
pub const REFERENCE: &str = concat!(
    "pub use ::std::process::{Child,Command,ExitStatus,Output,Stdio};\npub use ::std::os::unix::process::{CommandExt,ExitStatusExt};\npub use ::std::string::String as Text;\n",
    r#"#[macro_export]
macro_rules! pre_exec_affinity {
    ($builder:ident, $mask:ident, $original:expr) => { $builder.pre_exec($original) };
}
"#,
);
const SOURCE: &str = include_str!("command/lib.rt");
const HOST: &str = include_str!("command/host.rs");
const PROOFS: &str = include_str!("command/proofs/Lib.antt");

#[cfg(test)]
mod child_tests;
#[cfg(test)]
mod exec_tests;
mod hook;
#[cfg(test)]
mod hook_tests;
mod imports;
#[cfg(test)]
mod output_tests;
#[cfg(test)]
mod reap_tests;
#[cfg(test)]
mod socket_tests;
#[cfg(test)]
mod status_tests;
#[cfg(test)]
mod store_tests;
#[cfg(test)]
mod tests;

pub(super) fn candidate(records: &str) -> bool {
    records.lines().any(|line| {
        line.starts_with("command_path\t")
            || line.starts_with("command_group\t")
            || line.starts_with("command_parameter\t")
            || line.starts_with("child_borrow\t")
    })
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
enum Handle {
    #[default]
    Command,
    Child,
}

impl Handle {
    fn is_command(&self) -> bool {
        *self == Self::Command
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize)]
struct Parameter {
    unit: String,
    function: String,
    index: usize,
    #[serde(default, skip_serializing_if = "Handle::is_command")]
    handle: Handle,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    result: Option<Returned>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
enum Returned {
    Output,
}

#[derive(Eq, PartialEq)]
enum Site {
    Hook(hook::Hook),
    Path(usize, String, Option<Parameter>),
    Group { end: usize, roles: Vec<String> },
    Child { end: usize, calls: usize, param: Parameter },
    Method(String, String),
    View(String),
    Decode(usize),
    Text(usize, String),
    Flow(usize, String),
    Wait(usize, String),
    Mapper { name: String, unit: String, function: String },
    Pass { end: usize, implicit: bool, param: Parameter, how: String },
}

fn read(src: &Path, id: &str, facts: &str) -> Result<modules::Sites<Site>> {
    let mut sites = modules::Sites::new();
    let mut imported = false;
    let range = |lo, hi| -> Result<_> {
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "invalid command path");
        Ok((file, start, end))
    };
    let path = |lo, hi, role: &str, param| -> Result<_> {
        let (file, start, end) = range(lo, hi)?;
        Ok((file, start, Site::Path(end, role.to_string(), param)))
    };
    for row in facts.lines().filter(|s| s.starts_with("command_") || s.starts_with("child_")) {
        let (file, start, site) = match row.split('\t').collect::<Vec<_>>().as_slice() {
            ["child_refuse", place] => bail!("unsupported child process borrow at {place}"),
            ["child_borrow", lo, hi, calls, function, index] => {
                let (file, start, end) = range(lo, hi)?;
                let calls = calls.parse()?;
                ensure!(calls > 0, "empty child process borrow");
                let param = Parameter {
                    unit: id.into(),
                    function: function.to_string(),
                    index: index.parse()?,
                    handle: Handle::Child,
                    result: None,
                };
                (file, start, Site::Child { end, calls, param })
            }
            ["command_refuse", reason, place] => {
                bail!("unsupported std::process::Command at {place}: {reason}")
            }
            ["command_hook", lo, mid, hi, builder, field, unit, record, function, initializer] => {
                let (file, start, end) = range(lo, hi)?;
                let (other, body) = at(src, mid)?;
                ensure!(file == other && start < body && body < end, "invalid hook boundaries");
                let operation = hook::Operation {
                    unit: unit.to_string(),
                    record: record.to_string(),
                    function: function.to_string(),
                    initializer: initializer.to_string(),
                };
                (
                    file,
                    start,
                    Site::Hook(hook::Hook {
                        body,
                        end,
                        builder: builder.to_string(),
                        captured: field.to_string(),
                        operation,
                    }),
                )
            }
            ["command_group", lo, hi, kinds] => {
                let (file, start, end) = range(lo, hi)?;
                let roles = kinds.split(',').map(String::from).collect::<Vec<_>>();
                imported |=
                    roles.iter().any(|s| matches!(s.as_str(), "Child" | "Command" | "ExitStatus" | "Output" | "Stdio"));
                (file, start, Site::Group { end, roles })
            }
            [
                "command_path",
                role @ ("import" | "new" | "stream" | "result" | "wait" | "unix_import" | "callback" | "child_field"
                | "wait_return"),
                lo,
                hi,
            ] => {
                imported |= *role == "import";
                path(lo, hi, role, None)?
            }
            ["command_parameter", lo, hi, function, index, kind @ ("plain" | "output")] => {
                let result = (*kind == "output").then_some(Returned::Output);
                let param = Parameter {
                    unit: id.into(),
                    function: function.to_string(),
                    index: index.parse()?,
                    handle: Handle::Command,
                    result,
                };
                path(lo, hi, "parameter", Some(param))?
            }
            [
                "command_pass",
                lo,
                hi,
                implicit,
                unit,
                function,
                index,
                how @ ("plain" | "unwrap" | "ok_try" | "is_ok" | "is_err" | "err" | "child_id"),
            ] => {
                let (file, start) = at(src, lo)?;
                let (other, end) = at(src, hi)?;
                ensure!(other == file && start < end, "invalid command borrow");
                let handle = if *how == "child_id" { Handle::Child } else { Handle::Command };
                let result = (!matches!(*how, "plain" | "child_id")).then_some(Returned::Output);
                let implicit: bool = implicit.parse()?;
                ensure!(handle.is_command() || !implicit, "implicit child process borrow");
                let param = Parameter {
                    unit: unit.to_string(),
                    function: function.to_string(),
                    index: index.parse()?,
                    handle,
                    result,
                };
                (file, start, Site::Pass { end, implicit, param, how: how.to_string() })
            }
            [
                "command_method",
                place,
                name @ ("arg0" | "exec" | "arg" | "args" | "get_args" | "get_program" | "stdin" | "stdout" | "stderr"
                | "inherit" | "null" | "piped" | "from" | "current_dir" | "env" | "env_remove" | "new"
                | "output" | "status" | "spawn" | "id" | "kill" | "wait" | "from_raw"),
                args,
            ] => {
                let (file, start) = at(src, place)?;
                (file, start, Site::Method(name.to_string(), args.to_string()))
            }
            ["command_mapper", place, name, unit, function] => {
                let (file, start) = at(src, place)?;
                (
                    file,
                    start,
                    Site::Mapper { name: name.to_string(), unit: unit.to_string(), function: function.to_string() },
                )
            }
            [
                "command_wait",
                lo,
                hi,
                kind @ ("pass" | "code" | "success" | "display" | "signal" | "stopped_signal" | "core_dumped"
                | "continued" | "into_raw"),
            ] => {
                let (file, start, end) = range(lo, hi)?;
                (file, start, Site::Wait(end, kind.to_string()))
            }
            ["command_decode", lo, hi] => {
                let (file, start, end) = range(lo, hi)?;
                (file, start, Site::Decode(end))
            }
            ["command_text", lo, hi, kind @ ("lines" | "display")] => {
                let (file, start, end) = range(lo, hi)?;
                (file, start, Site::Text(end, kind.to_string()))
            }
            ["command_flow", lo, hi, kind @ ("configure" | "receive")] => {
                let (file, start, end) = range(lo, hi)?;
                (file, start, Site::Flow(end, kind.to_string()))
            }
            ["command_view", place, field @ ("status" | "stdout" | "stderr")] => {
                let (file, start) = at(src, place)?;
                (file, start, Site::View(field.to_string()))
            }
            _ => bail!("unrecognized command operation {row}"),
        };
        ensure!(sites.entry(file).or_default().insert(start, site).is_none(), "duplicate command use at {start}");
    }
    if !imported {
        for (path, file) in &sites {
            let code = fs::read_to_string(path)?;
            for (&start, site) in file {
                if let Site::Path(end, role, _) = site
                    && role != "unix_import"
                {
                    ensure!(
                        matches!(
                            code.get(start..*end),
                            Some(
                                "std::process::Command"
                                    | "::std::process::Command"
                                    | "std::process::Child"
                                    | "::std::process::Child"
                                    | "std::process::Output"
                                    | "::std::process::Output"
                                    | "std::process::Stdio"
                                    | "::std::process::Stdio"
                                    | "std::process::ExitStatus"
                                    | "::std::process::ExitStatus"
                            )
                        ),
                        "command name without a resolved private import"
                    );
                }
            }
        }
    }
    Ok(sites)
}

// The type at both ends is an opaque box. Avoid sending it to an
// unadapted dependency or trusting a stale library with a similar name.
fn check_borrows(
    root: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    helper: &str,
    sites: &modules::Sites<Site>,
) -> Result<BTreeSet<Parameter>> {
    let mut local = BTreeSet::new();
    let mut calls = BTreeSet::new();
    for site in sites.values().flat_map(|f| f.values()) {
        match site {
            Site::Path(_, _, Some(param)) | Site::Child { param, .. } => {
                ensure!(local.insert(param.clone()), "duplicate command parameter");
            }
            Site::Pass { param, .. } => {
                calls.insert(param);
            }
            _ => {}
        }
    }
    let mut imported = BTreeMap::<&str, BTreeSet<Parameter>>::new();
    for param in calls {
        if param.unit == id {
            ensure!(local.contains(param), "unchecked local command parameter {param:?}");
            continue;
        }
        if !imported.contains_key(param.unit.as_str()) {
            let mut deps = p.deps.iter().filter(|package| ident(package) == param.unit);
            let dep = deps.next().context("command callee is not a direct dependency")?;
            ensure!(deps.next().is_none(), "ambiguous command callee");
            let label = labels.get(dep).context("missing translated command callee")?;
            let dir = support::checked_package(root, label, &param.unit)?;
            ensure!(
                support::dependency(root, &dir, MANIFEST, NAME)?.as_deref() == Some(helper),
                "different command helper at {dep}"
            );
            let manifest: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
            imported.insert(&param.unit, serde_json::from_value(manifest["parameters"].clone())?);
        }
        ensure!(imported[param.unit.as_str()].contains(param), "unchecked command parameter {param:?}");
    }
    Ok(local)
}

// A matching spelling isn't evidence that the library preserved the
// success value. Check the actual selected impl, not the trait declaration.
fn check_adapters(
    root: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    inspections: [(&str, &modules::Sites<Site>); 2],
) -> Result<()> {
    let mut providers = BTreeMap::<&str, BTreeSet<String>>::new();
    for (facts, sites) in inspections {
        for site in sites.values().flat_map(|f| f.values()) {
            let Site::Mapper { function, unit, .. } = site else {
                continue;
            };
            let witness = format!("status_passthrough\t{function}");
            let checked = |rows: &str| rows.lines().filter(|line| *line == witness).count() == 1;
            if unit == id {
                ensure!(checked(facts), "unchecked local exit status adapter {function}");
                continue;
            }
            if !providers.contains_key(unit.as_str()) {
                let mut candidates = p.deps.iter().filter(|name| ident(name) == *unit);
                let dep = candidates.next().context("exit status adapter must be a direct dependency")?;
                ensure!(candidates.next().is_none(), "ambiguous exit status adapter provider");
                providers.insert(unit, provider::validate(root, dep, labels, r)?);
            }
            ensure!(providers[unit.as_str()].contains(function), "unchecked exit status adapter {unit}{function}");
        }
    }
    Ok(())
}

fn rewrite(src: &Path, sites: modules::Sites<Site>) -> Result<Vec<Value>> {
    let mut events = Vec::new();
    let mut changed = false;
    for (file, occurrences) in sites {
        let path = file.strip_prefix(src)?;
        let mut code = fs::read_to_string(&file)?;
        let mut deferred = Vec::new();
        let mut last = 0;
        for (start, site) in occurrences {
            ensure!(last <= start, "overlapping command sites");
            match site {
                Site::Hook(hook) => {
                    let new = hook.replacement(&code, start)?;
                    events.push(json!({"path":path,"byte":start,"method":"pre_exec","replacement":new,
                        "resized":new.len()!=hook.body-start,"capture":hook.captured,"operation":hook.operation,
                        "hook_sha256":digest_bytes(&code.as_bytes()[hook.body..hook.end])}));
                    deferred.push((start..hook.body, new));
                    last = hook.end;
                    changed = true;
                }
                Site::Group { end, roles } => {
                    let original = code.get(start..end).context("invalid process import boundary")?;
                    let new = imports::rewrite(original, &roles, &code[end..])
                        .with_context(|| format!("unsupported std::process::Command import at {path:?}:{start}"))?;
                    let resized = original.len() != new.len();
                    events.push(json!({"path":path,"byte":start,"role":"group","leaves":roles,"replacement":new,"resized":resized}));
                    deferred.push((start..end, new));
                    last = end;
                    changed = true;
                }
                Site::Child { end, calls, .. } => {
                    let new = match code.get(start..end) {
                        Some("std::process::Child") => "::rt_command::Child",
                        Some("::std::process::Child") => "::rt_command  ::Child",
                        _ => bail!("expected a directly named std::process::Child parameter"),
                    };
                    ensure!(new.len() == end - start, "child type changed width");
                    events.push(json!({"path":path, "byte":start, "calls":calls, "replacement":new}));
                    code.replace_range(start..end, new);
                    changed = true;
                    last = end;
                }
                Site::Path(end, role, _) => {
                    let text = code.get(start..end).context("invalid command path boundary")?;
                    let new = match text {
                        "std::os::unix::process::CommandExt" if role == "unix_import" => {
                            "::rt_command          ::CommandExt"
                        }
                        "::std::os::unix::process::CommandExt" if role == "unix_import" => {
                            "::rt_command            ::CommandExt"
                        }
                        "std::os::unix::process::ExitStatusExt" if role == "unix_import" => {
                            "::rt_command          ::ExitStatusExt"
                        }
                        "::std::os::unix::process::ExitStatusExt" if role == "unix_import" => {
                            "::rt_command            ::ExitStatusExt"
                        }
                        _ if role == "unix_import" => {
                            bail!("expected direct Unix process trait import at {path:?}:{start}")
                        }
                        "std::process" if role == "import" => "::rt_command",
                        "::std::process" if role == "import" => "::rt_command  ",
                        "std::process::Child" => "::rt_command::Child",
                        "::std::process::Child" => "::rt_command  ::Child",
                        "std::process::Output" => "::rt_command::Output",
                        "::std::process::Output" => "::rt_command  ::Output",
                        "std::process::Stdio" => "::rt_command::Stdio",
                        "::std::process::Stdio" => "::rt_command  ::Stdio",
                        "std::process::ExitStatus" => "::rt_command::ExitStatus",
                        "::std::process::ExitStatus" => "::rt_command  ::ExitStatus",
                        "std::process::Command" => "::rt_command::Command",
                        "::std::process::Command" => "::rt_command  ::Command",
                        _ if role != "import" && syn::parse_str::<syn::Ident>(text).is_ok() => {
                            events.push(json!({"path":path,"byte":start,"role":role,"binding":text}));
                            last = end;
                            continue;
                        }
                        _ => bail!("expected a direct std::process::Command path at {path:?}:{start}"),
                    };
                    ensure!(new.len() == end - start, "command path changed width");
                    code.replace_range(start..end, new);
                    events.push(json!({"path":path,"byte":start,"role":role,"replacement":new}));
                    changed = true;
                    last = end;
                }
                Site::Method(name, args) => {
                    last = start + name.len();
                    ensure!(code.get(start..last) == Some(name.as_str()), "command method source mismatch");
                    events.push(json!({"path":path,"byte":start,"method":name,"arguments":args}));
                }
                Site::Wait(end, role) => {
                    let name = code.get(start..end).context("invalid exit status variable")?;
                    syn::parse_str::<syn::Ident>(name).context("indirect exit status variable")?;
                    events.push(json!({"path":path,"byte":start,"wait":role,"variable":name}));
                    last = end;
                }
                Site::Mapper { name, unit, function } => {
                    last = start + name.len();
                    ensure!(code.get(start..last) == Some(name.as_str()), "unsupported mapped exit status spelling");
                    events.push(json!({"path":path,"byte":start,"mapper":name,"unit":unit,"function":function}));
                }
                Site::Flow(end, kind) => {
                    let call = code.get(start..end).context("invalid command callback")?;
                    syn::parse_str::<syn::ExprPath>(call).context("expected direct command callback")?;
                    events.push(json!({"path":path,"byte":start,"call":call,"flow":kind}));
                    last = end;
                }
                Site::Decode(end) => {
                    let from = code.get(start..end).context("missing UTF-8 constructor")?;
                    ensure!(
                        matches!(
                            from,
                            "String::from_utf8" | "std::string::String::from_utf8" | "::std::string::String::from_utf8"
                        ),
                        "unsupported UTF-8 constructor path"
                    );
                    let to = "::rt_command::Text::from_utf8";
                    deferred.push((start..end, to.to_owned()));
                    events.push(json!({"path":path,"byte":start,"decode":from,"replacement":to}));
                    last = end;
                }
                Site::Text(end, kind) => {
                    let name = code.get(start..end).context("invalid decoded command variable")?;
                    syn::parse_str::<syn::Ident>(name).context("indirect decoded command variable")?;
                    events.push(json!({"path":path,"byte":start,"text":kind,"variable":name}));
                    last = end;
                }
                Site::View(field) => {
                    last = start + field.len();
                    ensure!(code.get(start..last) == Some(field.as_str()), "captured field source mismatch");
                    events.push(json!({"path":path,"byte":start,"field":field}));
                }
                Site::Pass { end, implicit, param, how } => {
                    let borrow = code.get(start..end).context("invalid command borrow boundary")?;
                    if implicit {
                        syn::parse_str::<syn::Ident>(borrow).context("expected a reborrowed parameter")?;
                    } else {
                        let expr =
                            syn::parse_str::<syn::ExprReference>(borrow).context("command borrow source mismatch")?;
                        ensure!(
                            expr.mutability.is_some() == param.handle.is_command()
                                && matches!(*expr.expr, syn::Expr::Path(_)),
                            "expected a borrowed process handle"
                        );
                    }
                    events.push(json!({"path":path,"byte":start,"callee":param,"reborrow":implicit,"received":how}));
                    last = end;
                }
            }
        }
        for (range, name) in deferred.into_iter().rev() {
            code.replace_range(range, &name);
        }
        syn::parse_file(&code)?;
        fs::write(&file, code)?;
    }
    ensure!(changed, "no direct std::process::Command binding");
    Ok(events)
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "command handle needs an extern prelude");
    let inspect = |test| -> Result<_> {
        let facts = r.discover_mode(id, p, src, test)?;
        let sites = read(src, id, &facts)?;
        Ok((facts, sites))
    };
    let (regular, library) = inspect(false)?;
    let (testing, tests) = inspect(true)?;
    check_adapters(root, id, p, labels, r, [(&regular, &library), (&testing, &tests)])?;
    let label = support::publish_rust_adapter(root, NAME, SOURCE, HOST, PROOFS)?;
    let parameters = check_borrows(root, id, p, labels, &label, &library)?;
    check_borrows(root, id, p, labels, &label, &tests)?;
    let merged = modules::merge(src, id, p, r, library, tests, "command uses")?;
    let hooks = merged
        .sites
        .values()
        .flat_map(|m| m.values())
        .filter_map(|s| match s {
            Site::Hook(h) => Some(&h.operation),
            _ => None,
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|op| op.verify(p, r))
        .collect::<Result<Vec<_>>>()?;
    let id_only =
        merged.sites.values().flat_map(|use_sites| use_sites.values()).all(|site| matches!(site, Site::Child { .. }));
    // Fully qualified callback bounds change the compiler-generated
    // parameter name. An imported Command keeps its original spelling.
    let mut bounds = modules::Sites::new();
    let mut other = modules::Sites::new();
    for (file, uses) in merged.sites {
        let text = fs::read_to_string(&file)?;
        for (start, site) in uses {
            let bound = matches!(&site,Site::Path(end,role,_) if role=="callback"
                && matches!(text.get(start..*end),Some("std::process::Command"|"::std::process::Command")));
            let map = if bound { &mut bounds } else { &mut other };
            map.entry(file.clone()).or_default().insert(start, site);
        }
    }
    let mut sites = Vec::new();
    let bound_count: usize = bounds.values().map(|m| m.len()).sum();
    let rename = (!bounds.is_empty()).then_some(|| {
        sites = rewrite(src, bounds)?;
        Ok(())
    });
    let rest =
        r.check_facade_steps(id, p, src, (NAME, REFERENCE), merged.inputs.as_ref(), (rename, || rewrite(src, other)))?;
    sites.extend(rest);
    let change = json!({
        "native_hook_comparisons":hooks,
        "rule":if id_only {"borrowed child process ID"} else {"process command builder"},"classification":"foreign","library":label,
        "fixed_width":sites.iter().all(|s|s.get("decode").is_none() && s["resized"]!=true),"sites":sites,"separate":merged.separate,"parameters":parameters,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),
        "source_sha256":digest_bytes(SOURCE.as_bytes()),"host_sha256":digest_bytes(HOST.as_bytes()),
        "proofs_sha256":digest_bytes(PROOFS.as_bytes()),
        "anonymous_bounds":bound_count,
        "verification":"Resolved standard types and methods. Compared typed Rust bodies for changed anonymous parameter spellings and qualified Rust MIR for remaining edits against re-exports in the library and tests.",
        "limit":"Linux OS strings, standard Command and spawned Child behind Rust FFI handles. A shared child borrow permits only the checked inherent ID reader. Kill and wait run on the original Rust owner. A private tuple variant can hold that owner. An inherent method can return a checked match of child waits, mapped raw statuses and errors. Unix arg0 changes the first argument. An isolated pre_exec CPU mask operation must match the native code and relocations of the Linux affinity hook. The Rust host owns the mask and executes the hook after fork. A successful exec replaces the current process. An exec failure must move into Result::Err directly or via a final local, optionally inside a local error record. A copyable Unix wait word preserves raw status, including core, signal, stop and continuation information. Rust decodes the word and implements Display. A private retry helper may accept a direct noncapturing configuration callback and return a checked Output. The host owns captured buffers, including successful UTF-8 conversions. Decoded text permits borrowed str::lines and Display. I/O errors use the Rattle standard library. Owned streams transfer their descriptor to Rust without dup. Rattle checks that the number fits a nonnegative C int. The live descriptor and sole ownership remain foreign obligations. No public value layout or proof of the host calls.",
    });
    crate::save_json(&src.parent().context("missing library root")?.join(MANIFEST), &change)?;
    Ok((label, change))
}

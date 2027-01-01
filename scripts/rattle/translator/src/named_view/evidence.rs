//! Match original and projected observations by their original source
//! positions. A generated delegate is transparent only after verifying
//! both definitions it calls and the exact item called by its clients.
use super::{edit::Plan, *};
use syn::spanned::Spanned;

#[derive(Debug, PartialEq, Eq)]
enum Point {
    Root(usize),
    Other(String),
}
impl Point {
    fn root(&self) -> Result<usize> {
        if let Self::Root(n) = self { Ok(*n) } else { bail!("expected a direct definition in lib.rs") }
    }
}

#[derive(Debug, Eq, PartialEq)]
struct Call {
    owner: Point,
    expression: Point,
    target: Point,
    generic: bool,
    method: String,
}

#[derive(Default)]
pub(super) struct Evidence {
    pub name: String,
    pub site: usize,
    pub field: String,
    pub element: String,
    pub cast: usize,
    pub owner: String,
    pub projections: BTreeMap<usize, String>,
    pub equality: Option<(usize, usize)>,
    pub layout: (usize, usize),
    owner_def: String,
    definition: String,
    derives: BTreeSet<String>,
    fields: BTreeSet<(usize, usize, usize)>,
    identities: BTreeSet<usize>,
    calls: Vec<Call>,
}

impl Evidence {
    pub(super) fn read(src: &Path, rows: &str, name: &str, plan: Option<&Plan<'_>>) -> Result<Self> {
        let after = plan.is_some();
        let point = |loc: &str| -> Result<Point> {
            if loc == "expanded" || loc.starts_with("DefPathHash(") {
                return Ok(Point::Other(loc.into()));
            }
            let (path, byte) = at(src, loc)?;
            if path == src.join("lib.rs") {
                Ok(Point::Root(if let Some(p) = plan { p.original(byte)? } else { byte }))
            } else {
                Ok(Point::Other(format!("{}:{byte}", path.strip_prefix(src)?.display())))
            }
        };
        let mut e = Self { name: name.to_owned(), ..Default::default() };
        let mut complete = false;
        let mut roles = BTreeSet::new();
        let mut rhs = None;
        let mut conversion = None;
        for line in rows.lines() {
            ensure!(!complete, "extra view records");
            let row = line.split('\t').collect::<Vec<_>>();
            match row.as_slice() {
                ["shape", phase, location, field, element, size, align, def] => {
                    ensure!(phase.parse::<bool>()? == after && e.definition.is_empty(), "unexpected view phase");
                    e.definition = def.to_string();
                    e.site = point(location)?.root()?;
                    e.field = field.to_string();
                    e.element = element.to_string();
                    e.layout = (size.parse()?, align.parse()?);
                }
                ["compare_owner", location, def, method] if !after && rhs.is_none() => {
                    rhs = Some(*def);
                    e.equality = Some((point(location)?.root()?, point(method)?.root()?));
                }
                ["projection", location, role, owner, def] if !after => {
                    if e.owner.is_empty() {
                        e.owner = owner.to_string();
                        e.owner_def = def.to_string();
                    }
                    ensure!(
                        e.owner == *owner
                            && e.owner_def == *def
                            && roles.insert(*role)
                            && e.projections.insert(point(location)?.root()?, role.to_string()).is_none(),
                        "ambiguous slice view ownership"
                    );
                }
                ["derive", path] => {
                    ensure!(e.derives.insert(path.to_string()), "duplicate view derive");
                }
                ["observe", owner, expression, target, generic, _, method] => {
                    e.calls.push(Call {
                        owner: point(owner)?,
                        expression: point(expression)?,
                        target: point(target)?,
                        generic: generic.parse()?,
                        method: method.to_string(),
                    });
                }
                ["field", owner, location, expr] => {
                    ensure!(
                        e.fields.insert((point(owner)?.root()?, point(location)?.root()?, point(expr)?.root()?)),
                        "duplicated field access"
                    );
                }
                ["identity", expression] if !after => {
                    ensure!(e.identities.insert(point(expression)?.root()?), "duplicate slice conversion");
                }
                ["cast", loc, "true"] if !after && conversion.is_none() => conversion = Some(point(loc)?.root()?),
                ["make", loc] if after && conversion.is_none() => {
                    let (path, pos) = at(src, loc)?;
                    let p = plan.context("missing projected source")?;
                    let old = p.constructor.context("missing conversion")?;
                    ensure!(
                        path == src.join("lib.rs") && p.construction(pos, old)?,
                        "changed borrowed view construction"
                    );
                    conversion = Some(old);
                }
                ["complete"] => complete = true,
                ["unsupported_generic", item] => bail!("generic operation on named view needs review: {item}"),
                ["foreign" | "unknown_abi", item] => bail!("named view exposed through foreign ABI at {item}"),
                _ => bail!("unsupported named view evidence: {line}"),
            }
        }
        ensure!(rhs.is_none_or(|def| e.owner_def == def), "slice comparison with other than its owner");
        e.cast = conversion.context("missing direct slice view conversion")?;
        ensure!(
            complete && !e.definition.is_empty() && (after || roles.contains("Deref")),
            "incomplete named view information"
        );
        Ok(e)
    }

    pub(super) fn compatible(&self, other: &Self) -> Result<()> {
        ensure!(
            self.site == other.site
                && self.name == other.name
                && self.layout == other.layout
                && self.element == other.element
                && self.field == other.field
                && self.cast == other.cast,
            "changed named view layout, definition or constructor"
        );
        Ok(())
    }

    pub(super) fn compare(&self, after: Self, plan: &Plan<'_>) -> Result<Value> {
        self.compatible(&after)?;
        ensure!(
            self.definition == after.definition && self.fields == after.fields && self.projections == plan.projections,
            "changed named view identity, projections or field accesses"
        );
        let mut expected = self.derives.clone();
        expected.extend(["core::clone::Clone", "core::clone::TrivialClone", "core::marker::Copy"].map(str::to_owned));
        ensure!(after.derives == expected, "changed derived view traits");
        let uses: BTreeSet<_> = self.fields.iter().map(|s| s.2).collect();
        ensure!(
            self.identities == plan.identities
                && uses.len() == self.fields.len()
                && uses == plan.identities.union(&plan.borrows).copied().collect(),
            "field access must be a shared borrow or a resolved slice identity"
        );
        let mut identities = self.identities.clone();
        let mut old = self.calls.iter().filter(|call| {
            !(call.method == "as_ref" && matches!(&call.expression,Point::Root(n) if identities.remove(n)))
        });
        let delegates = Delegates::parse(plan)?;
        let mut new = vec![];
        let mut generated = BTreeMap::<usize, Vec<Call>>::new();
        for mut call in after.calls {
            if let Point::Root(n) = call.owner
                && n >= plan.text.len()
            {
                generated.entry(n).or_default().push(call);
                continue;
            }
            if let Point::Root(n) = call.target
                && n >= plan.text.len()
            {
                let def = delegates.destinations.get(&n).context("call to unrecognized view helper")?;
                ensure!(def.0 == call.method, "changed forwarded method");
                call.target = Point::Root(def.1);
            }
            new.push(call);
        }
        if let Some((_, method)) = self.equality {
            let pos = delegates.equality.context("missing borrowed comparison")?;
            let calls = generated.remove(&pos).context("missing borrowed comparison body")?;
            ensure!(
                matches!(calls.as_slice(),[c] if c.generic && c.method=="eq" && c.target==Point::Root(method)),
                "borrowed comparison did not call the original equality implementation"
            );
        } else {
            ensure!(delegates.equality.is_none(), "unexpected borrowed comparison");
        }
        ensure!(generated.len() == delegates.bodies.len(), "missing generated view methods");
        for (owner, (method, target)) in delegates.bodies {
            let body = generated.remove(&owner).context("unverified view delegate")?;
            let [invoke, project] = body.as_slice() else { bail!("view delegate has other calls") };
            ensure!(
                invoke.target == Point::Root(target)
                    && invoke.method == method
                    && !invoke.generic
                    && project.target == Point::Root(delegates.deref)
                    && project.method == "deref"
                    && !project.generic
                    && project.expression == invoke.expression,
                "incorrect method selected in view delegate"
            );
        }
        for (index, call) in new.iter().enumerate() {
            let wanted = old.next().context("additional named view call")?;
            ensure!(wanted == call, "view call {index} changed from {wanted:?} to {call:?}");
        }
        ensure!(old.next().is_none() && identities.is_empty(), "missing call or unresolved identity");
        Ok(json!({"view":self.definition,"owner":self.owner_def,"field_reads":uses.len(),"calls":new.len(),
            "sha256":digest_bytes(format!("{new:?}").as_bytes())}))
    }
}

struct Delegates {
    deref: usize,
    destinations: BTreeMap<usize, (String, usize)>,
    bodies: BTreeMap<usize, (String, usize)>,
    equality: Option<usize>,
}
impl Delegates {
    fn parse(plan: &Plan<'_>) -> Result<Self> {
        let start = plan.text.len();
        let mut destinations = BTreeMap::new();
        let mut bodies = BTreeMap::new();
        let mut deref = None;
        let mut equality = None;
        for item in syn::parse_file(&plan.generated)?.items {
            match item {
                syn::Item::Mod(m) if m.ident == plan.module => {
                    for member in m.content.context("missing projected module")?.1 {
                        if let syn::Item::Trait(t) = member
                            && t.ident == "Deref"
                        {
                            for part in t.items {
                                if let syn::TraitItem::Fn(f) = part
                                    && f.sig.ident == "deref"
                                {
                                    deref = Some(start + f.sig.ident.span().byte_range().start);
                                }
                            }
                        }
                    }
                }
                syn::Item::Impl(i) if i.trait_.is_some() => {
                    let [syn::ImplItem::Fn(f)] = i.items.as_slice() else { bail!("unexpected view trait") };
                    ensure!(
                        f.sig.ident == "eq" && equality.replace(start + f.sig.span().byte_range().start).is_none(),
                        "ambiguous comparison body"
                    );
                }
                syn::Item::Impl(i) => {
                    for member in i.items {
                        let syn::ImplItem::Fn(f) = member else { bail!("unexpected delegate") };
                        let name = f.sig.ident.to_string();
                        let target = plan.forwards[&name];
                        destinations.insert(start + f.sig.ident.span().byte_range().start, (name.clone(), target));
                        bodies.insert(start + f.vis.span().byte_range().start, (name, target));
                    }
                }
                _ => bail!("unexpected generated item"),
            }
        }
        ensure!(destinations.len() == plan.forwards.len(), "missing forwarder");
        Ok(Self { deref: deref.context("missing Deref witness")?, destinations, bodies, equality })
    }
}

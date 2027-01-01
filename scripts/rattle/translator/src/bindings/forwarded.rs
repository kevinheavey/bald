//! A direct consumer can re-export the supplier as a module. Additional
//! names used only through that module must be witnessed by their own
//! callers, in both builds, before they can enlarge the published API.
use super::*;

pub(super) type Approved = BTreeMap<String, (Inventory, Value)>;

struct User {
    entries: Request,
    source: String,
    via: BTreeSet<String>,
    relays: bool,
}

#[derive(Default)]
pub(super) struct Candidates {
    users: BTreeMap<String, User>,
    pub(super) refused: BTreeMap<String, String>,
}

pub(super) struct Inputs<'a, 'g> {
    pub(super) graph: &'a Graph,
    pub(super) r: &'a Resolver<'g>,
    pub(super) provider: &'a str,
    pub(super) runtime: &'a Runtime,
    pub(super) bodies: &'a Bodies,
}

impl Inputs<'_, '_> {
    fn read(&self, name: &str, via: BTreeSet<String>, scope: &Value) -> Result<User> {
        let p = &self.graph[name];
        let provider = self.provider;
        ensure!(
            !p.test_deps.contains(provider)
                && p.procedures.is_empty()
                && (p.blockers.is_empty() || crate::entry::candidate(p)),
            "unavailable re-export consumer"
        );
        ensure!(
            scope["expected_units"][ident(name)]["package_id"] == p.package_id,
            "re-export consumer is outside the application"
        );
        crate::resources::verify(p)?;
        let source = crate::emit::hash(&p.src)?;
        let mut entries = Request::new();
        let fetch = |test| self.r.through_uses(name, p, provider, test);
        let library = fetch(false)?;
        let (test, _) = TestScope::inspect(&ident(name), p, self.r, || fetch(true))?;
        let mut relays = false;
        for rows in [library, test.context("missing indirect test inventory")?] {
            let uses = demand(&mut entries, self.runtime, &ident(provider), &rows, self.bodies)?;
            ensure!(
                uses.private_calls.is_empty() && !declarations::requires_direct_edits(&entries),
                "indirect consumer needs its own binding edits"
            );
            relays |= !uses.modules.is_empty();
        }
        ensure!(source == crate::emit::hash(&p.src)?, "indirect consumer changed");
        Ok(User { entries, via, source, relays })
    }

    pub(super) fn capture(&self, order: &[String], approved: &Approved, scope: Option<&Value>) -> Candidates {
        let mut next = Candidates::default();
        let Some(scope) = scope else {
            return next;
        };
        let mut relays =
            approved.iter().filter(|(_, (i, _))| i.modules.is_some()).map(|(n, _)| n.clone()).collect::<BTreeSet<_>>();
        if relays.is_empty() {
            return next;
        }
        let direct = approved.values().flat_map(|(i, _)| i.entries.keys()).collect::<BTreeSet<_>>();
        for name in order {
            let p = &self.graph[name];
            if p.deps.contains(self.provider) || p.deps.is_disjoint(&relays) {
                continue;
            }
            let via = p.deps.intersection(&relays).cloned().collect();
            let discovered = self.read(name, via, scope).and_then(|user| {
                if user.relays {
                    relays.insert(name.clone());
                }
                if user.entries.keys().all(|key| direct.contains(key)) {
                    return Ok(());
                }
                // New names are limited to scalar aliases, constants and
                // fixed imports. A record may already be in the direct
                // inventory, but needs a direct witness to introduce it.
                for (key, value) in &user.entries {
                    ensure!(
                        direct.contains(key) || declarations::simple(value),
                        "indirect name {} requires a direct witness",
                        key.name
                    );
                }
                Catalog::new(
                    approved
                        .values()
                        .map(|(i, _)| &i.entries)
                        .chain(next.users.values().map(|u| &u.entries))
                        .chain([&user.entries]),
                )?;
                next.users.insert(name.clone(), user);
                Ok(())
            });
            if let Err(error) = discovered {
                next.refused.insert(name.clone(), format!("{error:#}"));
            }
        }
        next
    }
}

pub(super) struct Model {
    pub(super) dir: tempfile::TempDir,
    pub(super) lib: Metadata,
    pub(super) catalog: Catalog,
    pub(super) checks: BTreeMap<String, Value>,
}

impl Candidates {
    pub(super) fn active(&self) -> bool {
        !self.users.is_empty()
    }

    pub(super) fn withdraw(&mut self, why: &str) {
        for (name, _) in std::mem::take(&mut self.users) {
            self.refused.insert(name, why.to_owned());
        }
    }

    pub(super) fn combine(&mut self, inputs: &Inputs<'_, '_>, approved: &Approved) -> Result<Model> {
        loop {
            let trial = || -> Result<_> {
                let catalog = Catalog::new(
                    approved.values().map(|(i, _)| &i.entries).chain(self.users.values().map(|u| &u.entries)),
                )?;
                let dir = tempfile::tempdir()?;
                let lib = source(dir.path(), inputs.r, inputs.provider, &catalog.items)?;
                Ok(Model { dir, lib, catalog, checks: BTreeMap::new() })
            };
            let mut model = match trial() {
                Ok(m) => m,
                Err(error) if self.active() => {
                    self.withdraw(&format!("indirect declarations rejected: {error:#}"));
                    continue;
                }
                Err(error) => return Err(error),
            };
            if !self.active() {
                return Ok(model);
            }
            let mut graph = inputs.graph.clone();
            let provider = inputs.provider;
            graph.get_mut(provider).context("missing provider")?.src = model.dir.path().join("rust");
            let projected = Resolver::for_binding_replay(&graph, inputs.r)?;
            let replay = through::Replay { original: inputs.r, projected: &projected, provider };
            // Check both builds against the entire tentative union,
            // even for callers later blocked by an unrelated dependency.
            for (name, user) in &self.users {
                let p = &graph[name];
                let verify = || -> Result<Value> {
                    let library = replay.check(name, p, false)?;
                    let test = replay.check(name, p, true)?;
                    ensure!(user.source == crate::emit::hash(&p.src)?, "indirect input changed");
                    crate::resources::verify(p)?;
                    Ok(json!({"original_sha256":user.source,"via":user.via,"uses":model.catalog.uses(&user.entries),
                        "library":library,"test":test}))
                };
                match verify() {
                    Ok(result) => {
                        model.checks.insert(name.clone(), result);
                    }
                    Err(error) => {
                        self.refused.insert(name.clone(), format!("{error:#}"));
                    }
                }
            }
            if self.users.len() == model.checks.len() {
                return Ok(model);
            }
            self.users.retain(|n, _| model.checks.contains_key(n));
        }
    }
}

//! Verify the selected calls on both sides of the owner specialization.
//! Keep every body anchor. Bind all unchanged references, including
//! generic arguments, to the original source tokens.
use super::*;
use Role::*;

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Role {
    Construct,
    Raw,
    Leak,
    Destroy,
    Initialize,
    Data,
    Words,
    Read,
    Write,
    Deref,
    DerefMut,
}

#[derive(Default, Clone)]
pub(super) struct Roles {
    pub owner: String,
    methods: BTreeMap<Role, (String, String, String)>,
}
impl Roles {
    pub fn add(&mut self, role: Role, body: &Body, parameter: &str) -> Result<()> {
        let method = body.key.rsplit("::").next().context("anonymous owner method")?;
        syn::parse_str::<syn::Ident>(method)?;
        ensure!(
            self.methods
                .insert(role, (definition(&body.key)?.to_owned(), method.to_string(), parameter.to_string()))
                .is_none(),
            "ambiguous {role:?} owner method"
        );
        Ok(())
    }
    pub fn method(&self, role: Role) -> Result<&str> {
        self.methods.get(&role).map(|(_, name, _)| name.as_str()).with_context(|| format!("missing {role:?} method"))
    }
    pub fn role(&self, key: &str) -> Result<Option<Role>> {
        let target = definition(key)?;
        Ok(self.methods.iter().find(|(_, entry)| entry.0 == target).map(|(role, _)| *role))
    }
    pub fn complete(&self) -> Result<()> {
        for r in [Construct, Raw, Leak, Destroy, Initialize, Data, Words, Read, Write, Deref, DerefMut] {
            self.method(r)?;
        }
        Ok(())
    }
}
#[derive(Debug, Eq, PartialEq, Clone)]
pub(super) struct Call {
    pub position: String,
    pub target: String,
    pub args: String,
}
impl Call {
    pub fn core(&self, name: &str) -> bool {
        self.target.starts_with("core:")
            && self.target.split_once("):").is_some_and(|(_, path)| {
                path.strip_prefix("std::").or_else(|| path.strip_prefix("core::")) == Some(name)
            })
    }
    fn standard(&self, name: &str, args: &str) -> Result<()> {
        ensure!(self.core(name) && self.args == args, "expected core {name}<{args}>, got {self:?}");
        Ok(())
    }
}
#[derive(Debug)]
pub(super) struct Body {
    pub anchor: String,
    pub key: String,
    pub calls: Vec<Call>,
}
pub(super) type Bodies = BTreeMap<PathBuf, BTreeMap<usize, Body>>;
fn events(dir: &Path, unit: &str) -> Result<impl Iterator<Item = std::io::Result<String>>> {
    let lines = streams::reader(&dir.join(format!("{unit}.reach")))?.lines();
    Ok(lines.filter(|l| !matches!(l,Ok(s) if s.starts_with("M\t"))))
}
fn call(row: &str, body: &Body) -> Result<Call> {
    let fields = row.split('\t').collect::<Vec<_>>();
    let ["R", anchor, key, position, target, args] = fields.as_slice() else { bail!("unexpected owner reference") };
    ensure!(*anchor == body.anchor && *key == body.key, "mismatched reference owner");
    Ok(Call { position: position.to_string(), target: target.to_string(), args: args.to_string() })
}
pub(super) fn bodies(dir: &Path, unit: &str, source: &Unit) -> Result<Bodies> {
    let mut result = Bodies::new();
    let mut current = None;
    for row in events(dir, unit)? {
        let row = row?;
        if let Some(rest) = row.strip_prefix("D\t") {
            current = None;
            let (pos, key) = rest.split_once('\t').context("incomplete body record")?;
            if let Some((path, at)) = location(pos)
                && source.inputs.contains_key(Path::new(path))
            {
                let by_pos = result.entry(PathBuf::from(path)).or_default();
                ensure!(
                    by_pos.insert(at, Body { anchor: pos.into(), key: key.into(), calls: vec![] }).is_none(),
                    "overlapping owner bodies"
                );
                current = by_pos.get_mut(&at);
            }
        } else if let Some(ref mut body) = current {
            body.calls.push(call(&row, body)?);
        }
    }
    Ok(result)
}

// Removing an outer slice argument is the only type substitution at a
// consumer. Do not strip nested arrays or assume that a tuple has no comma.
fn element(s: &str, start: usize) -> Result<(String, &str)> {
    let inner = s.get(start..).context("missing first argument")?;
    ensure!(inner.starts_with('['), "non-slice use of specialized owner");
    let mut depth = 0usize;
    for (i, ch) in inner.char_indices() {
        if ch == '[' {
            depth += 1
        }
        if ch == ']' {
            depth -= 1;
            if depth == 0 {
                let ty = &inner[1..i];
                syn::parse_str::<Type>(ty)?;
                return Ok((format!("{}{ty}{}", &s[..start], &inner[i + 1..]), ty));
            }
        }
    }
    bail!("invalid slice argument")
}
pub(super) struct Checks {
    pub roles: Roles,
    // Call anchor -> position at which we wrap the argument in NonNull.
    pub transfers: BTreeMap<String, String>,
    pub calls: BTreeSet<String>,
}
impl Checks {
    pub fn describe(&self) -> Value {
        json!({"owner":self.roles.owner,
            "methods":self.roles.methods.iter().map(|(r,(id,name,_))|json!({"operation":format!("{r:?}"),"id":id,"method":name})).collect::<Vec<_>>(),
            "raw_transfers":self.transfers.len(),"consumer_calls":self.calls.len()})
    }
    fn name(&self, key: &str) -> Result<String> {
        if self.roles.role(key)? != Some(Construct) {
            return Ok(key.to_string());
        }
        let begin = format!("{}::<", self.roles.owner);
        let start = key.rfind(&begin).context("missing slice impl path")? + begin.len();
        Ok(element(key, start)?.0)
    }
    fn ordinary(&self, old: &Body, new: &Body, files: &[anchors::Change], seen: &mut BTreeSet<String>) -> Result<()> {
        let mut actual = new.calls.iter();
        for c in &old.calls {
            let mut expected = c.clone();
            expected.position = relocate(files, &c.position)?;
            expected.target = self.name(&c.target)?;
            let target = self.roles.role(&c.target)?;
            if matches!(target, Some(Leak | Raw | Construct)) {
                ensure!(
                    self.calls.contains(&c.position) && seen.insert(c.position.clone()),
                    "unplanned owner call {c:?}"
                );
            }
            if self.roles.role(&old.key)? == Some(Construct)
                && (c.core("prelude::v1::Ok") || c.core("prelude::v1::Err"))
            {
                let owner = format!("{}<", self.roles.owner);
                let start = c.args.find(&owner).context("unexpected constructor return type")? + owner.len();
                expected.args = element(&c.args, start)?.0;
            }
            if matches!(target, Some(Leak | Raw)) {
                expected.args = element(&c.args, 0)?.0;
            }
            let got = actual.next().context("missing specialized call")?;
            ensure!(got == &expected, "expected {expected:?}, saw {got:?}");
            if target == Some(Raw) {
                let position = self.transfers.get(&c.position).context("raw owner outside the checked handoff")?;
                let conversion = actual.next().context("missing non-null slice transfer")?;
                let (_, item) = element(&c.args, 0)?;
                ensure!(conversion.position == relocate(files, position)?, "moved pointer handoff");
                let root = if conversion.args.starts_with("core::") { "core" } else { "std" };
                conversion.standard("convert::From::from", &format!("{root}::ptr::NonNull<[{item}]>,&mut [{item}]"))?;
            }
        }
        ensure!(actual.next().is_none(), "extra call in {}", old.key);
        Ok(())
    }
}
fn relocate(files: &[anchors::Change], s: &str) -> Result<String> {
    if let Some((file, _)) = location(s)
        && let Some(change) = files.iter().find(|c| c.path == Path::new(file))
    {
        change.relocate(s)
    } else {
        Ok(s.into())
    }
}

impl Checks {
    fn operations(&self, old: &Body, new: &Body, role: Role) -> Result<()> {
        let param = &self.roles.methods[&role].2;
        let slice = format!("[{param}]");
        let method = |call: &Call, role: Role| -> Result<()> {
            ensure!(
                self.roles.role(&call.target)? == Some(role) && &call.args == param,
                "unexpected {role:?} call {call:?}"
            );
            Ok(())
        };
        match (role, old.calls.as_slice(), new.calls.as_slice()) {
            (Initialize, [ctor, marker], [kept]) => {
                ctor.standard("ptr::NonNull::<T>::new_unchecked", param)?;
                marker.standard("marker::PhantomData", param)?;
                ensure!(kept.target == marker.target && kept.args == marker.args, "pointee marker changed");
            }
            (Data, [raw], [cast, wide]) => {
                raw.standard("ptr::NonNull::<T>::as_ptr", param)?;
                cast.standard("ptr::mut_ptr::<impl *mut T>::cast", &format!("{slice},{param}"))?;
                wide.standard("ptr::NonNull::<T>::as_ptr", &slice)?;
            }
            (Read, [data], [borrow]) => {
                method(data, Data)?;
                borrow.standard("ptr::NonNull::<T>::as_ref", &format!("{slice},'_"))?;
            }
            (Write, [data], [borrow]) => {
                data.standard("ptr::NonNull::<T>::as_mut", &format!("{param},'_"))?;
                borrow.standard("ptr::NonNull::<T>::as_mut", &format!("{slice},'_"))?;
            }
            (Leak, [raw, manual], [kept, from, data, len, words]) => {
                method(raw, Data)?;
                ensure!(
                    manual.core("mem::ManuallyDrop::<T>::new")
                        && kept.target == manual.target
                        && kept.args == manual.args,
                    "ownership suppression changed"
                );
                from.standard("slice::from_raw_parts_mut", &format!("'_,{param}"))?;
                method(data, Data)?;
                len.standard("ptr::NonNull::<[T]>::len", param)?;
                method(words, Words)?;
            }
            (
                Destroy,
                [layout, deref, drop, borrow, free, cast, words],
                [unwrap, array, len, storage, drop_slice, parts, data, count, pointer, release, erase, original],
            ) => {
                layout.standard("alloc::Layout::for_value", param)?;
                ensure!(deref.core("ops::Deref::deref"), "unexpected layout borrow");
                drop.standard("ptr::drop_in_place", param)?;
                method(borrow, Write)?;
                cast.standard("ptr::NonNull::<T>::cast", &format!("{param},u8"))?;
                method(words, Words)?;
                let root = if unwrap.args.starts_with("core::") { "core" } else { "std" };
                unwrap.standard(
                    "result::Result::<T, E>::unwrap",
                    &format!("{root}::alloc::Layout,{root}::alloc::LayoutError"),
                )?;
                array.standard("alloc::Layout::array", param)?;
                len.standard("ptr::NonNull::<[T]>::len", param)?;
                method(storage, Words)?;
                drop_slice.standard("ptr::drop_in_place", &slice)?;
                parts.standard("ptr::slice_from_raw_parts_mut", param)?;
                method(data, Data)?;
                count.standard("ptr::NonNull::<[T]>::len", param)?;
                method(pointer, Words)?;
                ensure!(release.target == free.target && release.args == free.args, "changed deallocator");
                erase.standard("ptr::NonNull::<T>::cast", &format!("{slice},u8"))?;
                method(original, Words)?;
            }
            _ => bail!("unexpected operations for {role:?} at {}", old.anchor),
        }
        Ok(())
    }
    pub fn validate(&self, before: &Path, after: &Path, unit: &str, files: &[anchors::Change]) -> Result<()> {
        let mut a = events(before, unit)?.peekable();
        let mut b = events(after, unit)?.peekable();
        ensure!(a.next().transpose()? == b.next().transpose()?, "owner unit changed");
        fn next(
            lines: &mut std::iter::Peekable<impl Iterator<Item = std::io::Result<String>>>,
        ) -> Result<Option<Body>> {
            let Some(line) = lines.next().transpose()? else { return Ok(None) };
            let Some((anchor, id)) = line.strip_prefix("D\t").and_then(|r| r.split_once('\t')) else {
                bail!("expected definition")
            };
            let mut body = Body { anchor: anchor.into(), key: id.into(), calls: vec![] };
            while lines.peek().is_some_and(|r| matches!(r,Ok(s) if s.starts_with("R\t"))) {
                let row = lines.next().unwrap()?;
                body.calls.push(call(&row, &body)?)
            }
            Ok(Some(body))
        }
        let mut seen = BTreeSet::new();
        while let Some(old) = next(&mut a)? {
            let new = next(&mut b)?.context("removed body in owner specialization")?;
            ensure!(
                new.key == self.name(&old.key)? && new.anchor == relocate(files, &old.anchor)?,
                "ownership body changed at {} ({}) vs {} ({})",
                old.anchor,
                old.key,
                new.anchor,
                new.key
            );
            match self.roles.role(&old.key)? {
                Some(role @ (Initialize | Data | Read | Write | Leak | Destroy)) => {
                    self.operations(&old, &new, role)?
                }
                _ => self.ordinary(&old, &new, files, &mut seen)?,
            }
        }
        ensure!(b.next().is_none() && self.calls == seen, "added body or missing ownership call");
        Ok(())
    }
}

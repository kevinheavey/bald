//! Consume a changed method only when rustc resolved it to the
//! precise sealed operation from this provider. Keep the original
//! argument range in place so other view and subscript edits apply.
use super::*;

#[derive(PartialEq, Eq)]
pub(super) struct Receiver {
    member: String,
    extension: String,
    mode: String,
    value: Span,
    pub configurations: usize,
}

impl Plan {
    pub(super) fn text_call(
        &mut self,
        src: &Path,
        method: &str,
        extension: &str,
        [lo, hi]: [&str; 2],
        facts: &[&str],
    ) -> Result<()> {
        let [mode, arg, end] = facts else { bail!("missing borrowed receiver adjustments") };
        let (file, a) = at(src, lo)?;
        let local = |site| -> Result<usize> {
            let (other, pos) = at(src, site)?;
            ensure!(file == other, "borrowed conversion across files");
            Ok(pos)
        };
        let b = local(hi)?;
        let value = (local(arg)?, local(end)?);
        let member = method.rsplit_once("::").context("missing borrowed method name")?.1;
        ensure!(
            a <= value.0
                && value.0 < value.1
                && value.1 < b
                && [member, extension].iter().all(|v| syn::parse_str::<syn::Ident>(v).is_ok()),
            "invalid borrowed conversion"
        );
        let calls = &mut self.files.entry(file).or_default().text_receivers;
        let mut receiver = Receiver {
            member: member.to_owned(),
            extension: extension.to_owned(),
            mode: (*mode).to_owned(),
            value,
            configurations: 1,
        };
        if let Some(prev) = calls.get(&(a, b)) {
            ensure!(prev == &receiver && self.configurations == 2, "different borrowed method dispatch");
            receiver.configurations += 1;
        }
        calls.insert((a, b), receiver);
        Ok(())
    }
}

impl Consumer<'_> {
    pub(super) fn text_conversion(&mut self, e: &Expr) -> Option<()> {
        let (lo, hi) = coords(e);
        let node = self.file.text_receivers.get(&(lo, hi))?;
        let arg = match e {
            Expr::MethodCall(m)
                if m.attrs.is_empty() && m.args.is_empty() && m.method == node.member && m.turbofish.is_none() =>
            {
                m.receiver.as_ref()
            }
            Expr::Call(c)
                if c.attrs.is_empty()
                    && c.args.len() == 1
                    && matches!(&*c.func,Expr::Path(p) if p.path.segments.last()?.ident==node.member) =>
            {
                c.args.first()?
            }
            _ => return None,
        };
        if coords(arg) != node.value {
            return None;
        }
        let trait_name = format!("{}{}", self.prefix, node.extension);
        let (target, adjust) = match node.mode.as_str() {
            "slice" => (format!("<&[::core::primitive::u8] as {trait_name}>"), ""),
            "slice_borrow" => (format!("<&[::core::primitive::u8] as {trait_name}>"), "&"),
            "array" => (trait_name, ""),
            "array_borrow" => (trait_name, "&"),
            "array_loan" => (trait_name, "&*"),
            _ => return None,
        };
        let wrap = if adjust.is_empty() { "" } else { "(" };
        let end = if adjust.is_empty() { ")" } else { "))" };
        let head = format!("{target}::{}({adjust}{wrap}", node.member);
        let (a, b) = node.value;
        self.named.set(true);
        self.file.text_receivers.remove(&(lo, hi));
        self.changes.0.push((lo..a, head));
        self.visit_expr(arg);
        self.changes.0.push((b..hi, end.to_owned()));
        Some(())
    }
}

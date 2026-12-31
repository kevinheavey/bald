//! A variadic argument has no expected type. A fixed reference
//! parameter adds a reborrow. Reproduce it explicitly only in a
//! private control, then compare the complete MIR.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

#[derive(Clone, Copy, PartialEq)]
enum Form {
    Binding,
    Shared,
    Exclusive,
}

fn form(arg: &str) -> Result<Form> {
    let expr = syn::parse_str::<syn::Expr>(arg)?;
    let (path, form) = match &expr {
        syn::Expr::Reference(b) if b.attrs.is_empty() => {
            (&*b.expr, if b.mutability.is_some() { Form::Exclusive } else { Form::Shared })
        }
        _ => (&expr, Form::Binding),
    };
    ensure!(
        matches!(path,syn::Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.segments.iter().all(|s|s.arguments.is_empty())),
        "expected a direct variadic reference argument"
    );
    Ok(form)
}
type Ranges = Vec<(std::path::PathBuf, usize, usize)>;
#[derive(Default)]
pub(super) struct Prepared {
    pub(super) edits: Vec<Value>,
    pub(super) inputs: Ranges,
    pub(super) outputs: Ranges,
}
pub(super) fn prepare(source: &Path, copy: &Path, rows: &[&str]) -> Result<Prepared> {
    use crate::storage::at;
    let mut files = BTreeMap::new();
    for row in rows {
        let fields = row.split('\t').collect::<Vec<_>>();
        let (lo, hi, ty, class, bits) = match fields.as_slice() {
            ["atomic_borrow", lo, hi, ty] if ty.starts_with("&::core::sync::atomic::Atomic") => {
                (*lo, *hi, *ty, "static", None)
            }
            ["local_borrow", lo, hi, ty] if ty.starts_with('&') && !ty.starts_with("&::core::sync::atomic::Atomic") => {
                (*lo, *hi, *ty, "local", None)
            }
            ["constant_borrow", lo, hi, bits, ty] => {
                let width = match *ty {
                    "&i8" | "&u8" => 8,
                    "&i16" | "&u16" => 16,
                    "&i32" | "&u32" => 32,
                    "&i64" | "&u64" | "&isize" | "&usize" => 64,
                    _ => bail!("unexpected variadic constant reference {ty}"),
                };
                let value = bits.parse::<u128>()?;
                ensure!(value.to_string() == *bits && value < (1u128 << width), "invalid variadic constant bits");
                (*lo, *hi, *ty, "constant", Some(*bits))
            }
            _ => bail!("invalid variadic reference evidence"),
        };
        let (file, start) = at(source, lo)?;
        let (other, end) = at(source, hi)?;
        ensure!(file == other && start < end, "unexpected variadic reference span");
        let prior = files.entry(file).or_insert_with(BTreeMap::new).insert(start, (end, ty, class, bits));
        ensure!(prior.is_none(), "repeated variadic reference argument");
    }
    crate::emit::copy(source, copy)?;
    let mut checked = Prepared::default();
    for (file, sites) in files {
        let path = file.strip_prefix(source)?;
        let dest = copy.join(path);
        let mut text = fs::read_to_string(&dest)?;

        let mut boundary = text.len();
        let mut delta = 0;
        for (&lo, &(hi, ty, _, _)) in &sites {
            checked.inputs.push((path.to_owned(), lo, hi));
            let n = if ty.starts_with("&mut ") { 6 } else { 2 };
            checked.outputs.push((path.to_owned(), lo + delta, hi + delta + n));
            delta += n;
        }
        for (lo, (hi, ty, class, bits)) in sites.into_iter().rev() {
            let exclusive = ty.starts_with("&mut ");
            let arg = text.get(lo..hi).context("invalid reference argument span")?;
            let form = form(arg)?;
            ensure!(
                hi <= boundary
                    && match form {
                        Form::Binding => class == "local",
                        Form::Shared => !exclusive,
                        Form::Exclusive => exclusive,
                    },
                "unexpected reborrow form"
            );
            let mut edit = json!({"file":path,"byte":lo,"argument":arg,"type":ty,"source":class});
            if let Some(bits) = bits {
                edit["bits"] = json!(bits);
            }
            checked.edits.push(edit);
            text.insert_str(lo, if exclusive { "&mut *" } else { "&*" });
            boundary = lo;
        }
        fs::write(dest, text)?;
    }
    Ok(checked)
}

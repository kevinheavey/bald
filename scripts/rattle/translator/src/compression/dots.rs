//! Fuse the two multiply-adds only for the selected descending taps
//! and the adjacent unit multipliers. Leave the general signed and
//! saturating operations available for every other use.
use super::*;

struct Call {
    op: String,
    input: usize,
    output: usize,
    bytes: [u8; 32],
    reads: usize,
}

struct Dots {
    calls: BTreeMap<(usize, usize), Call>,
    changes: Vec<(Range<usize>, String, &'static str)>,
}

impl Dots {
    fn read(&mut self, src: &Path, file: &Path, line: &str) -> Result<()> {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, op, start, end, input, output, data, reads] = fields.as_slice() else {
            bail!("unexpected packed factor record")
        };
        let (path, range) = span(src, start, end)?;
        if path != file {
            return Ok(());
        }
        let (a, input) = at(src, input)?;
        let (b, output) = at(src, output)?;
        ensure!(a == file && b == file && data.is_ascii() && data.len() == 64, "missing local packed factor");
        let mut bytes = [0; 32];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&data[2 * i..2 * i + 2], 16)?;
        }
        let call = Call { op: op.to_string(), input, output, bytes, reads: reads.parse()? };
        ensure!(self.calls.insert((range.start, range.end), call).is_none(), "ambiguous packed call");
        Ok(())
    }

    fn local<'a>(&self, stmt: &'a syn::Stmt) -> Option<(&Call, &'a syn::Ident, &'a syn::Ident, Range<usize>)> {
        let syn::Stmt::Local(l) = stmt else { return None };
        let syn::Pat::Ident(binding) = &l.pat else { return None };
        let init = l.init.as_ref()?;
        let syn::Expr::Call(c) = &*init.expr else { return None };
        let syn::Expr::Path(function) = &*c.func else { return None };
        let syn::Expr::Path(left) = c.args.first()? else { return None };
        let range = c.span().byte_range();
        let known = self.calls.get(&(range.start, range.end))?;
        if !l.attrs.is_empty()
            || init.diverge.is_some()
            || !c.attrs.is_empty()
            || !left.attrs.is_empty()
            || c.args.len() != 2
            || !function.path.is_ident(&known.op)
            || left.qself.is_some()
            || binding.ident.span().byte_range().start != known.output
        {
            return None;
        }
        Some((known, left.path.get_ident()?, &binding.ident, range))
    }
}

impl<'a> Visit<'a> for Dots {
    fn visit_block(&mut self, block: &'a syn::Block) {
        for (i, first) in block.stmts.iter().enumerate() {
            let Some((fact, data, intermediate, range)) = self.local(first) else { continue };
            if fact.op == "_mm256_sad_epu8" && fact.bytes == [0; 32] {
                self.changes.push((range, format!("self::__codec_sum8({data})"), "packed sum against zero"));
                continue;
            }
            let Some(next) = block.stmts.get(i + 1) else { continue };
            let Some((other, arg, out, _)) = self.local(next) else { continue };
            // No movement across a statement, no additional observation
            // of the intermediate and no re-evaluation of an expression.
            // 255 * (32 + 31) = 16065, hence no i16 saturation.
            if fact.op == "_mm256_maddubs_epi16"
                && other.op == "_mm256_madd_epi16"
                && fact.reads == 1
                && fact.output == other.input
                && intermediate == arg
                && fact.bytes == std::array::from_fn(|i| 32 - i as u8)
                && other.bytes == std::array::from_fn(|i| 1 - (i % 2) as u8)
            {
                let region = first.span().byte_range().start..next.span().byte_range().end;
                let weights = format!("self::__codec_words({:?})", fact.bytes);
                let result = format!("let {out} = self::__codec_taps({data}, {weights});");
                self.changes.push((region, result, "packed descending dot product"));
            }
        }
        syn::visit::visit_block(self, block);
    }
}

pub(super) fn specialize(
    src: &Path,
    file: &Path,
    tree: &syn::File,
    evidence: [&str; 2],
    edits: &mut Edits,
) -> Result<()> {
    let [lib, tests] =
        evidence.map(|rows| rows.lines().filter(|l| l.starts_with("codec_factor\t")).collect::<BTreeSet<_>>());
    // A changed factor, binding, location or use count falls back to
    // the ordinary per-intrinsic lowering in both configurations.
    let mut dots = Dots { calls: BTreeMap::new(), changes: vec![] };
    for record in lib.intersection(&tests) {
        dots.read(src, file, record)?;
    }
    dots.visit_file(tree);
    if !dots.changes.is_empty() {
        edits.entry(file.to_owned()).or_default().extend(dots.changes);
    }
    Ok(())
}

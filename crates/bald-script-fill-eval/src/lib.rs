//! The expression environment available while a fill is parsed.
use bald_script_decls::MemoryRegion;
use bald_script_env::BaseEnv;
use bald_script_expr::Expr;
use bald_script_operators::{BinOp, ConstantKind};
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};

// Each region query enters the general expression evaluator. Keep this
// independent nesting bound small enough for the default Rust test stack.
const REGION_QUERY_LIMIT: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pages<T> {
    pub max: T,
    pub common: T,
}
impl From<(Option<u64>, Option<u64>)> for Pages<Option<u64>> {
    fn from((max, common): (Option<u64>, Option<u64>)) -> Self {
        Self { max, common }
    }
}
impl Pages<Option<u64>> {
    /// Parsing previews deferred expressions even with conflicting CLI limits.
    pub fn preview(self, default_max: u64) -> Pages<u64> {
        Pages {
            max: self.max.unwrap_or(default_max.max(4096)).max(self.common.unwrap_or(4096)),
            common: self.common.unwrap_or(4096).min(self.max.unwrap_or(u64::MAX)),
        }
    }
    pub fn resolve(self, default_max: u64, default_common: u64) -> Result<Pages<u64>, String> {
        if let (Some(maximum), Some(common)) = (self.max, self.common)
            && common > maximum
        {
            return Err(format!("common page size ({common:#x}) > maximum page size ({maximum:#x})"));
        }
        let max = self.max.unwrap_or_else(|| default_max.max(self.common.unwrap_or(0)));
        Ok(Pages { max, common: self.common.unwrap_or(default_common.min(max)) })
    }
}
pub struct FillEnv<'a> {
    pub lld: bool,
    pub pages: Pages<Option<u64>>,
    pub regions: &'a [MemoryRegion],
    pub aliases: &'a [(bald_script_name::Name, bald_script_name::Name)],
    pub queries: Queries,
    pub missing_regions: Option<&'a RefCell<Vec<bald_script_name::Name>>>,
}
/// The region queries of one environment, as (region, whether its ORIGIN).
#[derive(Default)]
pub struct Queries {
    active: RefCell<Vec<(usize, bool)>>,
    /// Known values and how many nested queries each took, itself included.
    known: RefCell<FxHashMap<(usize, bool), (u64, usize)>>,
    /// The deepest nesting since the current query began.
    deepest: Cell<usize>,
}
impl FillEnv<'_> {
    fn region<const ORIGIN: bool>(&self, name: &[u8]) -> Option<u64> {
        if !self.lld {
            if let Some(missing) = self.missing_regions
                && !self.regions.iter().any(|region| region.name == name)
                && !self.aliases.iter().any(|(alias, _)| alias == name)
                && !missing.borrow().iter().any(|existing| existing == name)
            {
                missing.borrow_mut().push(name.into());
            }
            return Some(if ORIGIN { 0 } else { u64::MAX });
        }
        region_value(self.regions, self.aliases, &self.queries, self, name, ORIGIN)
    }
}
/// The ORIGIN (`origin`) or LENGTH of the last region named `name`, or
/// aliased by it, evaluated in `env`. `None` for an unknown region or a query
/// that recurses through `active`.
fn region_value(
    regions: &[MemoryRegion],
    aliases: &[(bald_script_name::Name, bald_script_name::Name)],
    queries: &Queries,
    env: &dyn bald_script_env::Env,
    name: &[u8],
    origin: bool,
) -> Option<u64> {
    let name = aliases.iter().find(|(alias, _)| alias == name).map_or(name, |(_, target)| target.as_bytes());
    let (index, region) = regions.iter().enumerate().rev().find(|(_, region)| region.name == name)?;
    let key = (index, origin);
    let depth = queries.active.borrow().len();
    if let Some(&(value, nested)) = queries.known.borrow().get(&key)
        && depth + nested <= REGION_QUERY_LIMIT
    {
        queries.deepest.set(queries.deepest.get().max(depth + nested));
        return Some(value);
    }
    if queries.active.borrow().contains(&key) || depth >= REGION_QUERY_LIMIT {
        return None;
    }
    queries.active.borrow_mut().push(key);
    let outer = queries.deepest.replace(depth + 1);
    let value = bald_script_expr::eval(if origin { &region.origin } else { &region.length }, env).ok();
    queries.active.borrow_mut().pop();
    // A failure may be due to the active queries.
    if let Some(value) = value {
        queries.known.borrow_mut().insert(key, (value, queries.deepest.get() - depth));
    }
    queries.deepest.set(outer.max(queries.deepest.get()));
    value
}
impl BaseEnv for FillEnv<'_> {
    fn lld(&self) -> bool {
        self.lld
    }
    fn dot(&self) -> u64 {
        0
    }
    fn symbol(&self, _: &[u8]) -> Option<u64> {
        None
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        Some((0, 0))
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn section_align(&self, _: &[u8]) -> Option<u64> {
        Some(1)
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.region::<true>(name)
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.region::<false>(name)
    }
    fn max_page_size(&self) -> u64 {
        if self.lld { 0 } else { self.pages.max.unwrap_or(0) }
    }
    fn common_page_size(&self) -> u64 {
        self.pages.common.unwrap_or(0)
    }
}

/// Rewrite only parse-stage consumers; layout expressions keep their usual rules.
pub fn evaluate(mut expression: Expr, env: &FillEnv<'_>) -> bald_script_parse_state::Result<u64> {
    if env.lld {
        validate_regions(&expression, env)?;
    }
    prepare(&mut expression, env)?;
    bald_script_expr::eval(&expression, env).map_err(|error| error.to_string().into())
}
#[expect(clippy::wildcard_enum_match_arm)]
fn validate_regions(e: &Expr, env: &FillEnv<'_>) -> bald_script_parse_state::Result<()> {
    match e {
        Expr::Origin(name) | Expr::Length(name) => {
            let name = env
                .aliases
                .iter()
                .find(|(alias, _)| alias == name)
                .map_or(name.as_bytes(), |(_, target)| target.as_bytes());
            if !env.regions.iter().any(|region| region.name == name) {
                return Err(format!("memory region not defined: {}", String::from_utf8_lossy(name)).into());
            }
        }
        Expr::CommandLine(_) => {}
        _ => {
            for child in e.children() {
                validate_regions(child, env)?;
            }
        }
    }
    Ok(())
}

#[expect(clippy::wildcard_enum_match_arm)]
fn prepare(e: &mut Expr, env: &FillEnv<'_>) -> bald_script_parse_state::Result<()> {
    let lld = env.lld;
    match e {
        Expr::Constant(ConstantKind::CommonPageSize) if lld => {
            return Err("unable to calculate page size".into());
        }
        Expr::SizeOf(_) | Expr::AlignOf(_) | Expr::Addr(_) | Expr::LoadAddr(_) | Expr::SizeOfHeaders if !lld => {
            return Err("nonconstant expression for fill value".into());
        }
        Expr::Dot if lld => return Err("unable to get location counter value".into()),
        Expr::Align(None, _) if !lld => return Err("nonconstant expression for fill value".into()),
        Expr::Align(Some(first), second) => {
            prepare(first, env)?;
            prepare(second, env)?;
            if lld {
                let value = bald_script_expr::eval(first, env).map_err(|error| error.to_string())?;
                bald_script_expr::eval(second, env).map_err(|error| error.to_string())?;
                *e = Expr::Num(value);
            }
        }
        Expr::Align(None, a) => {
            prepare(a, env)?;
            bald_script_expr::eval(a, env).map_err(|error| error.to_string())?;
            *e = Expr::Num(0);
        }
        Expr::Bin(op @ (BinOp::AndAnd | BinOp::OrOr), a, b) if lld => {
            prepare(a, env)?;
            let value = bald_script_expr::eval(a, env).map_err(|error| error.to_string())?;
            if (*op == BinOp::AndAnd && value == 0) || (*op == BinOp::OrOr && value != 0) {
                *e = Expr::Num(u64::from(value != 0));
            } else {
                prepare(b, env)?;
            }
        }
        Expr::Cond(c, a, b) => {
            prepare(c, env)?;
            let selected = if bald_script_expr::eval(c, env).map_err(|error| error.to_string())? != 0 { a } else { b };
            prepare(selected, env)?;
            *e = *selected.clone();
        }
        Expr::CommandLine(_) => {}
        _ => {
            for child in e.children_mut() {
                prepare(child, env)?;
            }
        }
    }
    Ok(())
}

/// GNU retains the written hexadecimal byte width through parentheses,
/// unary plus and ABSOLUTE, unless an operator makes it a numeric value.
pub fn lexical(
    parser: &mut bald_script_parse_state::Parser<'_>,
) -> bald_script_parse_state::Result<Option<bald_script_sections::Fill>> {
    parser.skip_ws();
    let start = parser.pos;
    let mut open = 0;
    loop {
        if parser.eat("(") {
            open += 1;
        } else if parser.eat("+") {
        } else if !parser.st.lld && parser.eat("ABSOLUTE") {
            parser.expect("(")?;
            open += 1;
        } else {
            break;
        }
    }
    let literal = parser.pos;
    let text = &parser.src[literal..];
    if text.starts_with(b"0x") || text.starts_with(b"0X") {
        let digits = text[2..].iter().take_while(|b| b.is_ascii_hexdigit()).count();
        parser.pos += 2 + digits;
        let closed = (0..open).all(|_| parser.eat(")"));
        parser.skip_ws();
        let suffix = parser.src.get(parser.pos).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
        // GNU ld's rule, for LLD mode too (LLD #63919): a bare hex literal
        // is its own byte pattern, so `=0xFF` fills with ff bytes.
        if digits > 0
            && closed
            && !parser.src.get(parser.pos).is_some_and(|b| {
                matches!(b, b'+' | b'-' | b'*' | b'/' | b'%' | b'<' | b'>' | b'&' | b'|' | b'^' | b'=' | b'!')
                    && (*b != b'/' || !bald_script_parse_state::discard_trailer(&parser.src[parser.pos..]))
            })
            && parser.peek() != Some(b'?')
            && (!suffix || parser.pos > literal + 2 + digits)
        {
            let hex = &parser.src[literal + 2..literal + 2 + digits];
            let mut bytes = Vec::with_capacity(digits.div_ceil(2));
            let digit = |b: u8| (b as char).to_digit(16).unwrap() as u8;
            if digits % 2 != 0 {
                bytes.push(digit(hex[0]));
            }
            bytes.extend(hex[digits % 2..].as_chunks::<2>().0.iter().map(|pair| digit(pair[0]) * 16 + digit(pair[1])));
            return Ok(Some(bald_script_sections::Fill { bytes }));
        }
    }
    parser.pos = start;
    Ok(None)
}

/// Re-evaluate GNU TYPE after the effective target and all page options are known.
/// Callers pass the same normalized page sizes used by layout. Fills deliberately
/// retain the values seen at their earlier parser phase.
pub fn resolve_types(
    sections: &mut bald_script_sections::Sections,
    pages: Pages<u64>,
) -> bald_script_parse_state::Result<()> {
    let regions = sections.regions().to_vec();
    let aliases = sections.aliases().to_vec();
    let env = TypeEnv { queries: Queries::default(), lld: sections.lld, pages, regions: &regions, aliases: &aliases };
    sections.resolve_types(|expression| -> bald_script_parse_state::Result<u32> {
        let value = bald_script_expr::eval(expression, &env).map_err(|error| error.to_string())?;
        Ok(value as u32)
    })
}

/// TYPE has a later page-constant phase than FILL. Its parser preview must
/// not reject a value that final options can make valid.
pub fn type_preview(
    expression: &Expr,
    lld: bool,
    pages: Pages<Option<u64>>,
    default_max: u64,
    regions: &[MemoryRegion],
    aliases: &[(bald_script_name::Name, bald_script_name::Name)],
) -> bald_script_parse_state::Result<(u32, bool)> {
    if lld {
        let env = FillEnv { lld, pages, regions, aliases, queries: Queries::default(), missing_regions: None };
        let value = evaluate(expression.clone(), &env)?;
        return Ok((value as u32, false));
    }
    let deferred = contains_late_values(expression);
    let env = TypeEnv { queries: Queries::default(), lld, regions, aliases, pages: pages.preview(default_max) };
    let value = bald_script_expr::eval(expression, &env)
        .map(|value| value as u32)
        .map_err(|error| bald_error::Diagnostic::from(error.to_string()));
    match value {
        Ok(value) => Ok((value, deferred)),
        Err(_) if deferred => Ok((0, true)),
        Err(error) => Err(error),
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn contains_late_values(e: &Expr) -> bool {
    match e {
        // GNU TYPE observes final region definitions, including redeclarations
        // and page constants reachable through any ORIGIN/LENGTH dependency.
        Expr::Constant(_) | Expr::Origin(_) | Expr::Length(_) => true,
        Expr::CommandLine(_) => false,
        _ => e.children().any(contains_late_values),
    }
}

/// TYPE reads actual region values in both drivers, unlike GNU FILL's
/// early placeholder values. The recursion guard is shared by nested regions.
struct TypeEnv<'a> {
    queries: Queries,
    lld: bool,
    pages: Pages<u64>,
    regions: &'a [MemoryRegion],
    aliases: &'a [(bald_script_name::Name, bald_script_name::Name)],
}
impl BaseEnv for TypeEnv<'_> {
    fn lld(&self) -> bool {
        self.lld
    }
    fn dot(&self) -> u64 {
        0
    }
    fn symbol(&self, _: &[u8]) -> Option<u64> {
        None
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        None
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        self.pages.max
    }
    fn common_page_size(&self) -> u64 {
        self.pages.common
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.region::<true>(name)
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.region::<false>(name)
    }
}
impl TypeEnv<'_> {
    fn region<const ORIGIN: bool>(&self, name: &[u8]) -> Option<u64> {
        region_value(self.regions, self.aliases, &self.queries, self, name, ORIGIN)
    }
}

#[test]
fn page_defaults_and_limits() {
    let requested = Pages { max: Some(2048), common: None };
    assert_eq!(requested.resolve(65536, 4096).unwrap(), Pages { max: 2048, common: 2048 });
    let conflicting = Pages { max: Some(4096), common: Some(8192) };
    assert!(conflicting.resolve(4096, 4096).is_err());
    assert_eq!(conflicting.preview(4096), Pages { max: 8192, common: 4096 });
}

#[test]
fn region_chains_that_read_each_region_twice() {
    let read = |index: usize| Box::new(Expr::Origin(format!("r{index}").into()));
    let regions: Vec<_> = (0..40)
        .map(|index| {
            let origin = match index {
                0 => Expr::Num(1),
                39 => Expr::Bin(BinOp::Add, read(39), read(0)),
                _ => Expr::Bin(BinOp::Add, read(index - 1), read(index - 1)),
            };
            MemoryRegion { origin, ..MemoryRegion::implicit(format!("r{index}").into()) }
        })
        .collect();
    let pages = Pages { max: 4096, common: 4096 };
    let env = |lld| TypeEnv { queries: Queries::default(), lld, regions: &regions, aliases: &[], pages };
    for lld in [false, true] {
        for order in [[31, 32, 20, 39], [20, 32, 31, 39]] {
            let env = env(lld);
            for index in order {
                let expected = (index < REGION_QUERY_LIMIT).then(|| 1 << index);
                assert_eq!(bald_script_expr::eval(&read(index), &env).ok(), expected, "r{index}");
            }
        }
    }
}

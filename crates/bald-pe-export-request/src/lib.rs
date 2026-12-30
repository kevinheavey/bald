//! PE export requests: the `/EXPORT:` grammar the command line, `.drectve`
//! sections and structured `.def` requests share.

use anyhow::{Context, Result, bail};
use bald_coff::CoffObject;
use bald_pe_write_types::{ExportRenames, ExportSymbol, ExportTarget};
use bstr::{BStr, BString, ByteSlice};

use std::num::NonZeroU16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExportNumbering {
    Auto,
    Named(NonZeroU16),
    Noname(NonZeroU16),
    /// GNU ld assigns a number even to a nameless export.
    GnuAutoNoname,
}
impl ExportNumbering {
    pub fn gnu(ordinal: Option<NonZeroU16>, noname: bool) -> Self {
        match (ordinal, noname) {
            (None, false) => Self::Auto,
            (None, true) => Self::GnuAutoNoname,
            (Some(n), true) => Self::Noname(n),
            (Some(n), false) => Self::Named(n),
        }
    }
    pub fn strict(ordinal: Option<NonZeroU16>, noname: bool) -> Result<Self> {
        match Self::gnu(ordinal, noname) {
            Self::GnuAutoNoname => bail!("a NONAME export requires an explicit ordinal before NONAME"),
            numbering @ (Self::Auto | Self::Named(_) | Self::Noname(_)) => Ok(numbering),
        }
    }
    pub fn number(self) -> Option<NonZeroU16> {
        match self {
            Self::Named(n) | Self::Noname(n) => Some(n),
            Self::Auto | Self::GnuAutoNoname => None,
        }
    }
    pub fn noname(self) -> bool {
        matches!(self, Self::Noname(_) | Self::GnuAutoNoname)
    }
}

// Store the destination tag alongside the other small fields. Nesting
// ExportTarget adds a word of padding to each request on 64-bit hosts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Destination {
    Local,
    Forwarder,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportRequest {
    /// The export's name: what the DLL export table lists unless
    /// `export_as` renames it, and what import libraries name their
    /// symbols for.
    pub name: BString,
    /// Local COFF definition, or the `DLL.symbol` destination of a forwarder.
    target: BString,
    destination: Destination,
    pub numbering: ExportNumbering,
    pub data: bool,
    pub private: bool,
    /// lld-link's CONSTANT: its import library's member is
    /// IMPORT_OBJECT_CONST, whose bare name is the address slot.
    pub constant: bool,
    /// The names it goes by besides `name`.
    pub renames: Option<Box<ExportRenames>>,
}

impl ExportRequest {
    pub fn new(name: BString, destination: ExportTarget, numbering: ExportNumbering) -> Self {
        let (target, destination) = match destination {
            ExportTarget::Local(name) => (name, Destination::Local),
            ExportTarget::Forwarder(name) => (name, Destination::Forwarder),
        };
        Self { name, target, destination, numbering, data: false, private: false, constant: false, renames: None }
    }
    pub fn set_local_target(&mut self, name: BString) {
        self.target = name;
        self.destination = Destination::Local;
    }
    /// Forward the export to its own target, `DLL.symbol`.
    pub fn set_forwarder(&mut self) {
        self.destination = Destination::Forwarder;
    }
    pub fn into_names(self) -> (BString, BString) {
        (self.name, self.target)
    }
    pub fn assign(self, ordinal: u16) -> AssignedExport {
        AssignedExport {
            name: self.name,
            target: self.target,
            destination: self.destination,
            ordinal,
            explicit_ordinal: self.numbering.number().is_some(),
            noname: self.numbering.noname(),
            data: self.data,
            private: self.private,
            constant: self.constant,
            renames: self.renames,
        }
    }

    pub fn target_name(&self) -> &BString {
        &self.target
    }
    pub fn is_forwarder(&self) -> bool {
        self.destination == Destination::Forwarder
    }

    /// The COFF symbol rooted by this export. A dotted unaliased spelling
    /// is still local, so use the decision made (by the parser, or for GNU
    /// ld by whether the target is defined) instead of re-parsing.
    pub fn local_target(&self) -> Option<&[u8]> {
        (!self.is_forwarder()).then_some(self.target_name().as_slice())
    }

    pub fn ordinal(&self) -> Option<u16> {
        self.numbering.number().map(NonZeroU16::get)
    }
    pub fn noname(&self) -> bool {
        self.numbering.noname()
    }

    pub fn export_as(&self) -> Option<&BStr> {
        self.renames.as_ref()?.export_as.as_ref().map(|s| s.as_bstr())
    }

    pub fn import_name(&self) -> Option<&BStr> {
        self.renames.as_ref()?.import_name.as_ref().map(|s| s.as_bstr())
    }

    /// The name the DLL export table lists.
    pub fn table_name(&self) -> &BStr {
        self.export_as().unwrap_or(self.name.as_bstr())
    }
}

/// Export request after the ordinal-assignment phase. Downstream PE writers
/// consume this type, so an export without an ordinal cannot reach them.
#[derive(Clone)]
pub struct AssignedExport {
    pub name: BString,
    target: BString,
    destination: Destination,
    pub ordinal: u16,
    /// Whether the request named `ordinal` rather than being numbered.
    pub explicit_ordinal: bool,
    pub noname: bool,
    pub data: bool,
    pub private: bool,
    pub constant: bool,
    pub renames: Option<Box<ExportRenames>>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<ExportRequest>() == 64 && size_of::<AssignedExport>() == 64);

impl AssignedExport {
    pub fn target_name(&self) -> &BString {
        &self.target
    }
    pub fn is_forwarder(&self) -> bool {
        self.destination == Destination::Forwarder
    }

    pub fn into_symbol(self) -> ExportSymbol {
        self.into_symbol_with_inferred_data(false)
    }

    /// An explicit DATA flag wins even when the target looks like code.
    #[inline]
    pub fn into_symbol_with_inferred_data(self, inferred_data: bool) -> ExportSymbol {
        ExportSymbol {
            name: self.name,
            target: Some(self.destination.with_name(self.target)),
            ordinal: self.ordinal,
            explicit_ordinal: self.explicit_ordinal,
            is_data: self.data || inferred_data,
            noname: self.noname,
            private: self.private,
            is_constant: self.constant,
            renames: self.renames,
        }
    }

    /// The name the DLL export table lists.
    pub fn table_name(&self) -> &BStr {
        (self.renames.as_ref())
            .and_then(|renames| renames.export_as.as_ref().map(|s| s.as_bstr()))
            .unwrap_or(self.name.as_bstr())
    }
}

impl Destination {
    fn with_name(self, name: BString) -> ExportTarget {
        match self {
            Self::Local => ExportTarget::Local(name),
            Self::Forwarder => ExportTarget::Forwarder(name),
        }
    }
}

/// What stands before the first comma of an export request.
struct Names<'a> {
    name: &'a [u8],
    target: &'a [u8],
    /// An `=` with a target of its own.
    aliased: bool,
    /// The last dot of such a target, which makes it a forwarder.
    dot: Option<usize>,
    /// The attributes, if there is a comma.
    rest: Option<&'a [u8]>,
}

/// Where the first comma is, or the end, and an equals sign before it.
#[inline]
fn delimiters(value: &[u8]) -> (usize, Option<usize>) {
    // Ordinary names have neither delimiter. Scan them once; for an alias,
    // resume at its target rather than scanning the public name again.
    match memchr::memchr2(b',', b'=', value) {
        Some(at) if value[at] == b'=' => {
            let end = memchr::memchr(b',', &value[at + 1..]).map_or(value.len(), |end| at + 1 + end);
            (end, Some(at))
        }
        Some(at) => (at, None),
        None => (value.len(), None),
    }
}

/// Cut a request into its names and its attributes.
#[inline]
fn names(value: &[u8]) -> Names<'_> {
    let (spec_end, equal) = delimiters(value);
    let spec = &value[..spec_end];
    let (name, target, aliased) = match equal {
        // lld-link exports `=sym` under the internal name, as `sym`.
        Some(0) if !spec[1..].contains(&b'.') => (&spec[1..], &spec[1..], false),
        Some(equal) => (&spec[..equal], &spec[equal + 1..], true),
        None => (spec, spec, false),
    };
    // link.exe and LLD interpret an aliased target containing a dot as a
    // forwarder even if a COFF definition happens to have that spelling. The
    // final component is a symbol or `#ordinal`; the preceding portion names
    // the destination module.
    let dot = if aliased { memchr::memrchr(b'.', target) } else { None };
    Names { name, target, aliased, dot, rest: value.get(spec_end + 1..) }
}

/// The attributes of an export request.
struct Attributes<'a> {
    numbering: ExportNumbering,
    data: bool,
    private: bool,
    constant: bool,
    export_as: Option<&'a [u8]>,
}

/// The number that lld-link reads in an ordinal, with LLVM's auto-sensed
/// radix: `@0x10` is 16 and `@010` is 8.
fn ordinal(number: &[u8], source: &str) -> Result<NonZeroU16> {
    let text = std::str::from_utf8(number).with_context(|| format!("{source}: /EXPORT ordinal is not ASCII"))?;
    let (radix, digits) = bald_args_spelling::auto_radix_digits(text);
    let parsed = if digits.starts_with(['+', '-']) { None } else { u16::from_str_radix(digits, radix).ok() };
    let parsed = parsed.with_context(|| format!("{source}: invalid /EXPORT ordinal `{text}`"))?;
    NonZeroU16::new(parsed).with_context(|| format!("{source}: /EXPORT ordinal must be from 1 through 65535"))
}

/// Read one attribute, which `after` follows if there is a comma. Whether
/// more can follow: `EXPORTAS` takes the rest.
fn attribute<'a>(
    attributes: &mut Attributes<'a>,
    option: &[u8],
    after: Option<&'a [u8]>,
    value: &[u8],
    source: &str,
) -> Result<bool> {
    let text = |bytes: &[u8]| BString::from(bytes);
    if option.eq_ignore_ascii_case(b"noname") {
        attributes.numbering =
            ExportNumbering::strict(attributes.numbering.number(), true).with_context(|| source.to_owned())?;
    } else if option.eq_ignore_ascii_case(b"data") {
        attributes.data = true;
    } else if option.eq_ignore_ascii_case(b"private") {
        attributes.private = true;
    } else if option.eq_ignore_ascii_case(b"constant") {
        attributes.constant = true;
    } else if option.eq_ignore_ascii_case(b"exportas") {
        let name = after.unwrap_or_default();
        if name.is_empty() || name.contains(&b',') {
            bail!("{source}: invalid EXPORTAS value `{}`", text(name));
        }
        attributes.export_as = Some(name);
        return Ok(false);
    } else if let Some(import) = option.strip_prefix(b"==").filter(|name| !name.is_empty()) {
        bail!("{source}: unsupported /EXPORT option `=={}`", text(import));
    } else if let Some(number) = option.strip_prefix(b"@") {
        let number = ordinal(number, source)?;
        // lld-link keeps the last of several.
        attributes.numbering = if attributes.numbering.noname() {
            ExportNumbering::Noname(number)
        } else {
            ExportNumbering::Named(number)
        };
    } else if !option.is_empty() {
        return Err(bald_error::unsupported(format!("{source}: unsupported /EXPORT option `{}`", text(option))));
    } else if after.is_some() {
        // lld's parseExport stops only at the end: `foo,` is foo, `foo,,data` an error.
        bail!("{source}: invalid /EXPORT: {}", text(value));
    }
    Ok(true)
}

/// The attributes in `rest`, which commas separate.
fn attributes<'a>(mut rest: Option<&'a [u8]>, value: &[u8], source: &str) -> Result<Attributes<'a>> {
    let mut attributes =
        Attributes { numbering: ExportNumbering::Auto, data: false, private: false, constant: false, export_as: None };
    while let Some(remaining) = rest {
        let (option, after) = match memchr::memchr(b',', remaining) {
            Some(comma) => (&remaining[..comma], Some(&remaining[comma + 1..])),
            None => (remaining, None),
        };
        rest = if attribute(&mut attributes, option, after, value, source)? { after } else { None };
    }
    Ok(attributes)
}

/// Parse the common grammar of command-line and `.drectve` `/EXPORT:`
/// requests. `EXPORTAS,name`, as in lld-link 23, takes the rest of the value
/// and so comes last.
pub fn parse_export(value: &[u8], source: &str) -> Result<ExportRequest> {
    let Names { name, target, aliased, dot, rest } = names(value);
    if name.is_empty() || target.is_empty() {
        bail!("{source}: /EXPORT directive has an empty public or target name");
    }
    if let Some(dot) = dot
        && (dot == 0 || dot + 1 == target.len())
    {
        bail!("{source}: /EXPORT forwarder has an empty module or symbol");
    }
    let Attributes { numbering, data, private, constant, export_as } = attributes(rest, value, source)?;
    // Unaliased requests retain the same byte spelling in both fields.
    let name = BString::from(name);
    let target = if aliased { BString::from(target) } else { name.clone() };
    let target = if dot.is_some() { ExportTarget::Forwarder(target) } else { ExportTarget::Local(target) };
    let mut request = ExportRequest::new(name, target, numbering);
    request.data = data;
    request.private = private;
    request.constant = constant;
    if let Some(name) = export_as {
        request.renames =
            Some(Box::new(ExportRenames { export_as: Some(BString::from(name)), ..ExportRenames::default() }));
    }
    Ok(request)
}

pub fn collect_exports(objects: &[CoffObject], explicit: &[ExportRequest]) -> Result<Vec<ExportRequest>> {
    let mut out = Vec::new();
    for object in objects {
        for value in object.directive_values(bald_coff_directive_option::DirectiveOption::Export) {
            let request = parse_export(value, &object.name)?;
            // Only a module-definition file names an import.
            if let Some(import) = request.import_name() {
                return Err(bald_error::unsupported(format!(
                    "{}: unsupported /EXPORT option `=={import}`",
                    object.name
                )));
            }
            out.push(request);
        }
    }
    out.extend_from_slice(explicit);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn data_inference_preserves_explicit_flags_and_export_names() {
        let named = parse_export(b"foo=bar,@3,DATA,EXPORTAS,baz", "test").unwrap().assign(3);
        let symbol = named.into_symbol_with_inferred_data(false);
        assert!(symbol.is_data && symbol.explicit_ordinal);
        assert_eq!(symbol.ordinal, 3);
        assert_eq!(symbol.name, "foo");
        assert_eq!(symbol.local_symbol().unwrap(), "bar");
        assert_eq!(symbol.export_as().unwrap(), "baz");

        let auto = parse_export(b"foo", "test").unwrap().assign(1);
        assert!(!auto.clone().into_symbol().is_data);
        let symbol = auto.into_symbol_with_inferred_data(true);
        assert!(symbol.is_data && !symbol.explicit_ordinal);
    }

    #[test]
    fn exportas_takes_the_rest_of_the_value() {
        let request = parse_export(b"foo=bar,@3,DATA,exportas,baz@4", "test").unwrap();
        assert_eq!(request.name, "foo");
        assert_eq!(request.target_name(), "bar");
        assert_eq!(request.ordinal(), Some(3));
        assert!(request.data);
        assert_eq!(request.export_as().map(|s| s.as_bytes()), Some(b"baz@4".as_slice()));
        assert_eq!(request.table_name(), "baz@4");
        for invalid in [&b"foo,EXPORTAS"[..], b"foo,EXPORTAS,", b"foo,EXPORTAS,a,b"] {
            let error = parse_export(invalid, "test").err().unwrap();
            assert!(error.to_string().contains("invalid EXPORTAS"), "{error}");
        }
    }

    #[test]
    fn an_empty_field_before_more_text_is_malformed() {
        assert!(parse_export(b"foo,,data", "test").is_err());
        assert!(parse_export(b"foo,", "test").is_ok());
        assert!(parse_export(b"foo,data,", "test").is_ok());
    }

    #[test]
    fn ordinals_take_llvms_auto_sensed_radix() {
        for (value, ordinal) in [("foo,@010", 8), ("foo,@0x20", 32), ("foo,@17", 17)] {
            let request = parse_export(value.as_bytes(), "test").unwrap();
            assert_eq!(request.ordinal(), Some(ordinal), "{value}");
        }
        let request = parse_export(b"foo,@1,@2", "test").unwrap();
        assert_eq!(request.ordinal(), Some(2));
        for invalid in ["foo,@+3", "foo,@0x", "foo,@0x10000", "foo,@09"] {
            assert!(parse_export(invalid.as_bytes(), "test").is_err(), "{invalid}");
        }
    }

    #[test]
    fn import_names_come_from_translated_definitions() {
        let request = parse_export(b"foo,@2,NONAME,EXPORTAS,baz", "test").unwrap();
        assert_eq!(request.import_name().map(|s| s.as_bytes()), None);
        assert_eq!(request.export_as().map(|s| s.as_bytes()), Some(b"baz".as_slice()));
        assert!(request.noname());
        let request = parse_export(b"foo", "test").unwrap();
        assert_eq!(request.table_name(), "foo");
        assert_eq!(request.renames, None);
    }
}

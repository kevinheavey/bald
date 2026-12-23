//! The component tree an Itanium C++ mangled name parses into, shaped like
//! GNU libiberty's so the printer can reproduce `c++filt`'s spelling, which
//! GNU ld's `extern "C++"` version-script patterns are written against.

/// A component's index in its [`Tree`].
pub type Id = u32;

/// What a component is. Unary components use `left`; binary ones `left`
/// and `right`, as libiberty's do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    RequiresExpr,
    ExprRequirement,
    TypeRequirement,
    NestedRequirement,
    StringLiteral,
    Subobject,
    SyntheticParam,
    SyntheticParamPack,
    ParameterPack,
    BitInt,
    /// A source name or other literal text.
    Name,
    QualName,
    LocalName,
    /// A function: its name and its function type.
    TypedName,
    Template,
    TemplateParam,
    FunctionParam,
    Ctor,
    Dtor,
    Vtable,
    Vtt,
    /// `left` is the base type, `right` the derived one.
    ConstructionVtable,
    Typeinfo,
    TypeinfoName,
    TypeinfoFn,
    Thunk,
    VirtualThunk,
    CovariantThunk,
    JavaClass,
    Guard,
    TlsInit,
    TlsWrapper,
    /// `left` names the object, `right` is a `Number`.
    Reftemp,
    HiddenAlias,
    TransactionClone,
    NonTransactionClone,
    TparmObj,
    /// A standard abbreviation's expansion (`Ss`, `Sa`, ...).
    SubStd,
    Restrict,
    Volatile,
    Const,
    RestrictThis,
    VolatileThis,
    ConstThis,
    ReferenceThis,
    RvalueReferenceThis,
    TransactionSafe,
    Noexcept,
    ThrowSpec,
    VendorTypeQual,
    Pointer,
    Reference,
    RvalueReference,
    Complex,
    Imaginary,
    /// `num` indexes [`builtin_info`].
    Builtin,
    /// `_Float<num>` with an optional `x` suffix (`text`).
    ExtendedBuiltin,
    VendorType,
    /// `u <source-name> I <type> E`: a vendor type transform such as
    /// `__remove_cvref(T)`, printed as LLVM prints it.
    TransformedType,
    FunctionType,
    ArrayType,
    PtrmemType,
    VectorType,
    ArgList,
    TemplateArgList,
    InitializerList,
    /// `num` indexes [`operator_info`].
    Operator,
    /// `num` is the argument count, `left` the name.
    ExtendedOperator,
    Conversion,
    Cast,
    Nullary,
    Unary,
    Binary,
    BinaryArgs,
    Trinary,
    TrinaryArg1,
    TrinaryArg2,
    Literal,
    LiteralNeg,
    Number,
    Decltype,
    PackExpansion,
    GlobalConstructors,
    GlobalDestructors,
    /// `left` is the parameter list, `num` the discriminator.
    Lambda,
    UnnamedType,
    Clone,
    /// `left` is the entity, `num` the argument index.
    DefaultArg,
    TaggedName,
    StructuredBinding,
    /// A friend declaration's name, printed with `[friend]`.
    Friend,
    /// `u <source-name> <template-args>`: a vendor extended expression,
    /// `left` the name and `right` the arguments.
    VendorExpr,
    /// A module (`left` the enclosing one, if dotted) and its next `right`
    /// source name; a partition prints with `:`.
    ModuleName,
    ModulePartition,
    /// `left` attached to module `right`: `f@M`.
    ModuleEntity,
    ModuleInit,
    /// An explicit object member function (`this` parameter).
    XobjMemberFunction,
    /// `left` with requires-clause `right`.
    Constraints,
    /// `left` with the conditions `right` of an `enable_if` attribute.
    EnableIf,
    /// A generic lambda's template parameters: `left` the first, each
    /// chained through `right`; the head's own `right` is the lambda's
    /// parameter list.
    TemplateHead,
    TemplateTypeParm,
    /// `left` is the parameter's type.
    TemplateNonTypeParm,
    /// `left` is the template's own head.
    TemplateTemplateParm,
    /// `left` is the parameter packed.
    TemplatePackParm,
}

impl Kind {
    /// A qualifier on a member function's `this` or its type, printed after
    /// the parameter list.
    pub fn is_function_qualifier(self) -> bool {
        matches!(
            self,
            Kind::RestrictThis
                | Kind::VolatileThis
                | Kind::ConstThis
                | Kind::ReferenceThis
                | Kind::RvalueReferenceThis
                | Kind::XobjMemberFunction
                | Kind::TransactionSafe
                | Kind::Noexcept
                | Kind::ThrowSpec
        )
    }

    /// A module name, which a substitution can name too.
    pub fn is_module(self) -> bool {
        matches!(self, Kind::ModuleName | Kind::ModulePartition)
    }

    pub fn is_cv(self) -> bool {
        matches!(self, Kind::Restrict | Kind::Volatile | Kind::Const)
    }
}

#[derive(Clone, Copy)]
pub enum ListKind {
    Arguments,
    TemplateArguments,
}

#[derive(Clone, Copy)]
pub enum StaticName {
    Name,
    StandardSubstitution,
}

/// The child, when required, is part of the numbered component's kind.
/// The tree still stores the ordinary node layout used by the printers.
#[derive(Clone, Copy)]
pub enum Numbered {
    BitInt(Id),
    Builtin,
    DefaultArg(Id),
    ExtendedBuiltin,
    ExtendedOperator(Id),
    FunctionParam,
    Lambda(Id),
    Number,
    Operator,
    SyntheticParam,
    TemplateParam,
    UnnamedType,
}

/// Text a component carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Text {
    None,
    /// A byte range of the mangled name.
    Input(u32, u32),
    Static(&'static str),
}

#[derive(Clone, Copy, Debug)]
pub struct Node {
    pub kind: Kind,
    pub left: Option<Id>,
    pub right: Option<Id>,
    pub num: i64,
    pub text: Text,
}

/// All components of one mangled name, and the name they slice.
pub struct Tree<'a> {
    pub input: &'a [u8],
    pub nodes: Vec<Node>,
}

impl<'a> Tree<'a> {
    pub fn new(input: &'a [u8]) -> Tree<'a> {
        Tree { input, nodes: Vec::new() }
    }

    pub fn add(&mut self, kind: Kind, left: Option<Id>, right: Option<Id>) -> Id {
        self.push(Node { kind, left, right, num: 0, text: Text::None })
    }

    pub fn name_from(&mut self, start: usize, len: usize) -> Id {
        self.push(Node {
            kind: Kind::Name,
            left: None,
            right: None,
            num: 0,
            text: Text::Input(start as u32, len as u32),
        })
    }

    #[inline]
    pub fn static_name(&mut self, name: StaticName, text: &'static str) -> Id {
        let kind = match name {
            StaticName::Name => Kind::Name,
            StaticName::StandardSubstitution => Kind::SubStd,
        };
        self.push(Node { kind, left: None, right: None, num: 0, text: Text::Static(text) })
    }

    #[inline]
    pub fn numbered(&mut self, component: Numbered, num: i64) -> Id {
        let (kind, left) = match component {
            Numbered::BitInt(dimension) => (Kind::BitInt, Some(dimension)),
            Numbered::Builtin => (Kind::Builtin, None),
            Numbered::DefaultArg(name) => (Kind::DefaultArg, Some(name)),
            Numbered::ExtendedBuiltin => (Kind::ExtendedBuiltin, None),
            Numbered::ExtendedOperator(name) => (Kind::ExtendedOperator, Some(name)),
            Numbered::FunctionParam => (Kind::FunctionParam, None),
            Numbered::Lambda(parameters) => (Kind::Lambda, Some(parameters)),
            Numbered::Number => (Kind::Number, None),
            Numbered::Operator => (Kind::Operator, None),
            Numbered::SyntheticParam => (Kind::SyntheticParam, None),
            Numbered::TemplateParam => (Kind::TemplateParam, None),
            Numbered::UnnamedType => (Kind::UnnamedType, None),
        };
        self.push(Node { kind, left, right: None, num, text: Text::None })
    }

    /// An empty list still needs a node to distinguish it from an absent list.
    #[inline]
    pub fn list(&mut self, list_kind: ListKind, mut items: Vec<Id>) -> Id {
        let kind = match list_kind {
            ListKind::Arguments => Kind::ArgList,
            ListKind::TemplateArguments => Kind::TemplateArgList,
        };
        let Some(last) = items.pop() else {
            return self.add(kind, None, None);
        };
        let mut list = self.add(kind, Some(last), None);
        while let Some(item) = items.pop() {
            list = self.add(kind, Some(item), Some(list));
        }
        list
    }

    pub fn is_void(&self, id: Id) -> bool {
        let node = self.node(id);
        node.kind == Kind::Builtin && node.num == i64::from(b'v' - b'a')
    }

    fn push(&mut self, node: Node) -> Id {
        self.nodes.push(node);
        (self.nodes.len() - 1) as Id
    }

    pub fn node(&self, id: Id) -> &Node {
        &self.nodes[id as usize]
    }

    pub fn node_mut(&mut self, id: Id) -> &mut Node {
        &mut self.nodes[id as usize]
    }

    pub fn kind(&self, id: Id) -> Kind {
        self.node(id).kind
    }

    pub fn left(&self, id: Id) -> Option<Id> {
        self.node(id).left
    }

    pub fn right(&self, id: Id) -> Option<Id> {
        self.node(id).right
    }

    pub fn text(&self, id: Id) -> &[u8] {
        match self.node(id).text {
            Text::None => b"",
            Text::Input(start, len) => &self.input[start as usize..(start + len) as usize],
            Text::Static(s) => s.as_bytes(),
        }
    }
}

/// How a builtin type's literals print.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiteralStyle {
    Default,
    Int,
    Unsigned,
    Long,
    UnsignedLong,
    LongLong,
    UnsignedLongLong,
    Bool,
    Float,
    Void,
}

mod tables;
use tables::{BUILTIN_RECORDS, NameSpan, OPERATOR_RECORDS, SUBSTITUTION_RECORDS, TABLE_NAMES};

#[inline]
fn table_text(span: NameSpan) -> &'static str {
    let start = usize::from(span.0);
    &TABLE_NAMES[start..start + usize::from(span.1)]
}

/// A builtin type's printed name and literal policy.
#[inline]
pub fn builtin_info(index: usize) -> (&'static str, LiteralStyle) {
    let (start, len, style) = BUILTIN_RECORDS[index];
    (table_text((start, len)), style)
}

/// Builtin indices of the `D` extensions.
pub const DECIMAL32: i64 = 26;
pub const HALF: i64 = 29;
pub const CHAR8: i64 = 30;
pub const NULLPTR: i64 = 33;
pub const FLOAT_N: i64 = 34;
pub const BFLOAT16: i64 = 35;

/// The operator spelled by its two-byte ABI code.
pub fn operator(code: [u8; 2]) -> Option<i64> {
    OPERATOR_RECORDS.binary_search_by_key(&u16::from_be_bytes(code), |row| row.0).ok().map(|index| index as i64)
}

/// (ABI code, printed name, operand count) of operator `index`.
#[inline]
pub fn operator_info(index: i64) -> (&'static str, &'static str, u8) {
    let (_, code, name, arity) = OPERATOR_RECORDS[index as usize];
    (table_text(code), table_text(name), arity)
}

/// Plain, constructor/destructor, and final-name spellings of an abbreviation.
pub fn standard_substitution(code: u8) -> Option<(&'static str, &'static str, &'static str)> {
    let (_, plain, full, last) = SUBSTITUTION_RECORDS.iter().find(|row| row.0 == code)?;
    Some((table_text(*plain), table_text(*full), table_text(*last)))
}

/// Parentheses protect template argument expressions from `>`/`>>` tokens.
#[derive(Clone, Copy, Default)]
pub struct ExpressionContext {
    pub template: bool,
    pub parentheses: u32,
}

#[cfg(test)]
mod tests {
    use super::{Kind, ListKind, StaticName, Tree};

    #[test]
    fn lists_preserve_empty_nodes_and_argument_order() {
        let mut tree = Tree::new(b"");
        let first = tree.static_name(StaticName::Name, "auto");
        let second = tree.static_name(StaticName::StandardSubstitution, "std");
        assert_eq!(tree.kind(first), Kind::Name);
        assert_eq!(tree.kind(second), Kind::SubStd);
        for (list, kind) in [(ListKind::Arguments, Kind::ArgList), (ListKind::TemplateArguments, Kind::TemplateArgList)]
        {
            let empty = tree.list(list, vec![]);
            assert_eq!(tree.kind(empty), kind);
            assert_eq!((tree.node(empty).left, tree.node(empty).right), (None, None));
            let head = tree.list(list, vec![first, second]);
            let tail = tree.node(head).right.unwrap();
            assert_eq!(tree.kind(head), kind);
            assert_eq!(tree.node(head).left, Some(first));
            assert_eq!(tree.kind(tail), kind);
            assert_eq!((tree.node(tail).left, tree.node(tail).right), (Some(second), None));
        }
    }
}

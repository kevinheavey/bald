//! Standard reference, Box and Cow implementations used to forward to
//! the unsized target. Reborrow that target for each call. In particular,
//! formatting a byte string need not be equivalent to formatting bytes.
use super::Family;
use anyhow::{Result, ensure};
use std::collections::BTreeSet;
use syn::{ImplItem, ItemImpl};

pub(super) fn record(item: &ItemImpl, tr: &str, target_view: bool, rules: &mut BTreeSet<String>) -> Result<()> {
    let name = match tr {
        "core::fmt::Display" | "core::fmt::Debug" => "fmt",
        "core::hash::Hash" => "hash",
        "core::cmp::Eq" => "",
        "core::cmp::Ord" => "cmp",
        "core::cmp::PartialOrd" | "core::cmp::PartialEq" => {
            let path = &item.trait_.as_ref().unwrap().1;
            if !target_view && !matches!(path.segments.last().unwrap().arguments, syn::PathArguments::None) {
                return Ok(());
            }
            if tr.ends_with("Ord") { "partial_cmp" } else { "eq" }
        }
        _ => return Ok(()),
    };
    ensure!(
        matches!(item.items.as_slice(),[ImplItem::Fn(m)] if m.sig.ident==name)
            || name.is_empty() && item.items.is_empty(),
        "unsupported companion trait override in {tr}"
    );
    rules.insert(tr.to_owned());
    Ok(())
}

pub(super) fn cow(f: &Family<'_>, root: &mut String) {
    // Keep Cow's actual storage for mutable, shared and consuming views.
    // An explicit, consuming two-way match can recover the original
    // payloads by transferring the allocation, never by cloning it.
    let parts = f.carrier("CowParts");
    let decl = parts.strip_prefix("crate::").unwrap();
    let cow = f.carrier("Cow");
    // Rattle's final Clone::clone_from and Rust's default are both
    // *dst = src.clone(). Cow overrides this only for two owners.
    // There it borrows src and calls clone_into on the view. The
    // inherited ToOwned default assigns exactly that borrow's to_owned
    // result. Replacing the one Vec payload drops the same old owner
    // after the same copy. Storage::check_cow rules out custom
    // conversions. traits::convert rejects a clone_into override.
    let loan = f.carrier("Borrow");
    let shared = f.view(false, "'a");
    let owner = &f.owner;
    let wrap = f.vector.op("wrap");
    let unwrap = f.vector.op("unwrap");
    let borrow_vec = f.vector.op("shared");
    let edit_vec = f.vector.op("mutable");
    let view = f.name;
    let borrow = f.shared;
    let access = f.access;
    if f.vector.traits.contains("core::default::Default") {
        // Cow::default starts in the owned variant. The original
        // owner's initializer decides the bytes and spare capacity.
        root.push_str(&format!(
            "
impl ::core::default::Default for {cow}<'_> {{
    #[inline]
    fn default() -> Self {{
        Self::__bald_owned(<{owner} as ::core::default::Default>::default())
    }}
}}
"
        ));
    }
    root.push_str(&format!(
        "
#[doc(hidden)]
pub enum {decl}<'a, O> {{ Borrowed({shared}), Owned(O) }}
impl ::core::clone::Clone for {cow}<'_> {{
    #[inline]
    fn clone(&self) -> Self {{
        match self.__bald_ref_parts() {{
            {parts}::Borrowed(v) => Self::__bald_borrowed(v),
            {parts}::Owned(v) => Self::__bald_owned(<{owner} as {loan}>::borrow(v).to_owned()),
        }}
    }}
}}
impl<'a> {cow}<'a> {{
    #[doc(hidden)] #[inline]
    pub fn __bald_cow_ref(&self) -> &::alloc::borrow::Cow<'a,[u8]> {{ &self.0 }}
    #[doc(hidden)] #[inline]
    pub fn __bald_borrowed(value: {shared}) -> Self {{
        Self(::alloc::borrow::Cow::Borrowed(value.{access}()))
    }}
    #[doc(hidden)] #[inline]
    pub fn __bald_owned(value: {owner}) -> Self {{
        Self(::alloc::borrow::Cow::Owned(value.{unwrap}()))
    }}
    #[doc(hidden)] #[inline]
    pub fn __bald_parts(self) -> {parts}<'a, {owner}> {{
        match self.0 {{
            ::alloc::borrow::Cow::Borrowed(v) => {parts}::Borrowed({view}::{borrow}(v)),
            ::alloc::borrow::Cow::Owned(v) => {parts}::Owned({owner}::{wrap}(v)),
        }}
    }}
    #[doc(hidden)] #[inline]
    pub fn __bald_ref_parts(&self) -> {parts}<'a, &{owner}> {{
        match &self.0 {{
            ::alloc::borrow::Cow::Borrowed(v) => {parts}::Borrowed({view}::{borrow}(*v)),
            ::alloc::borrow::Cow::Owned(v) => {parts}::Owned({owner}::{borrow_vec}(v)),
        }}
    }}
    #[doc(hidden)] #[inline]
    pub fn __bald_mut_parts(&mut self) -> {parts}<'a, &mut {owner}> {{
        match &mut self.0 {{
            ::alloc::borrow::Cow::Borrowed(v) => {parts}::Borrowed({view}::{borrow}(*v)),
            ::alloc::borrow::Cow::Owned(v) => {parts}::Owned({owner}::{edit_vec}(v)),
        }}
    }}
}}
"
    ));
}

// The new traits have the original target fixed to this byte family.
// Consequently the standard blanket implementations no longer apply.
// Always dispatch back to the referent's implementation, which can
// select a subrange or have side effects. Borrow has no such blanket.
fn references(f: &Family<'_>, rules: &BTreeSet<String>, root: &mut String) {
    let shared = f.view(false, "'_");
    let unique = f.view(true, "'_");
    // Rattle has &str but no &mut str. Keep the original exclusive
    // String borrow for the duration of a whole-string comparison.
    // No new allocation and no mutable access to UTF-8 bytes.
    let text = f.carrier("Text");
    if rules.contains("core::cmp::str") || rules.contains("core::convert::AsRef::str") {
        let name = text.strip_prefix("crate::").unwrap();
        root.push_str(&format!(
            "
extern crate alloc as __bald_text_storage;
#[doc(hidden)]
pub struct {name}<'a>(&'a mut __bald_text_storage::string::String);
impl<'a> {name}<'a> {{
    #[inline] pub fn __bald_str(s: &'a mut __bald_text_storage::string::String) -> Self {{ Self(s) }}
}}
impl ::core::convert::AsRef<[u8]> for {text}<'_> {{
    #[inline] fn as_ref(&self) -> &[u8] {{ self.0.as_str().as_bytes() }}
}}
"
        ));
    }
    if rules.contains("Borrow") {
        // In Rust &T implements Borrow<T>. The shared carrier is &T.
        let tr = f.carrier("Borrow");
        root.push_str(&format!("\nimpl {tr} for {shared} {{ #[inline] fn borrow(&self) -> {shared} {{ *self }} }}\n"));
    }
    for rule in ["AsRef", "AsMut"] {
        if !rules.contains(rule) {
            continue;
        }
        let tr = f.carrier(rule);
        let generic = format!("<T: {tr}>");
        let mut referents = vec![("T", generic.as_str())];
        for concrete in ["str", "[u8]"] {
            if rules.contains(&format!("core::convert::{rule}::{concrete}")) {
                referents.push((concrete, ""));
            }
        }
        for (ty, params) in referents {
            let callee = format!("<{ty} as {tr}>");
            if rule == "AsRef" {
                for qualifier in ["", "mut "] {
                    if ty == "str" && !qualifier.is_empty() {
                        root.push_str(&format!(
                            "
impl {tr} for {text}<'_> {{
    #[inline] fn as_ref(&self) -> {shared} {{ {callee}::as_ref(self.0.as_str()) }}
}}
"
                        ));
                        continue;
                    }
                    root.push_str(&format!(
                        "
impl{params} {tr} for &{qualifier}{ty} {{
    #[inline] fn as_ref(&self) -> {shared} {{ {callee}::as_ref(&**self) }}
}}
"
                    ));
                }
            } else {
                root.push_str(&format!(
                    "
impl{params} {tr} for &mut {ty} {{
    #[inline] fn as_mut(&mut self) -> {unique} {{ {callee}::as_mut(&mut **self) }}
}}
"
                ));
            }
        }
    }
}

pub(super) fn forward(f: &Family<'_>, rules: &BTreeSet<String>, module: &mut String, root: &mut String) {
    references(f, rules, root);
    let view = f.name;
    let shared = f.view(false, "'_");
    let unique = f.view(true, "'_");
    let freeze = f.view(false, "'a");
    let exclusive = f.view(true, "'a");
    let field = &f.field;
    let borrow = f.shared;
    let project = f.unique;
    let owner = &f.owner;
    module.push_str(&format!(
        "
impl<'a> {exclusive} {{
    #[doc(hidden)] #[inline]
    pub fn __bald_freeze(self) -> {freeze} {{ {view}::{borrow}(self.{field}) }}
}}
"
    ));
    root.push_str(&format!(
        "
impl {unique} {{
    #[inline] pub fn to_owned(&self) -> {owner} {{ self.__bald_shared().to_owned() }}
    #[inline] pub fn clone_into(&self,target:&mut {owner}) {{ self.__bald_shared().clone_into(target) }}
}}
"
    ));
    if rules.contains("core::cmp::PartialEq") {
        // Core forwards equality between &T and &mut T in both
        // directions. Borrow the exclusive carrier only for this call.
        root.push_str(&format!(
            "
impl ::core::cmp::PartialEq<{unique}> for {shared} {{
    #[inline] fn eq(&self, other: &{unique}) -> bool {{
        ::core::cmp::PartialEq::eq(self, &other.__bald_shared())
    }}
}}
impl ::core::cmp::PartialEq<{shared}> for {unique} {{
    #[inline] fn eq(&self, other: &{shared}) -> bool {{
        ::core::cmp::PartialEq::eq(&self.__bald_shared(), other)
    }}
}}
"
        ));
    }
    let targets =
        [("Unique", unique.clone()), ("Owned", f.carrier("Owned")), ("Cow", format!("{}<'_>", f.carrier("Cow")))];
    for (mode, ty) in targets {
        let cow = mode == "Cow";
        if cow && !rules.contains("Cow") {
            continue;
        }
        let (dest, member) = if cow { (&mut *root, "0") } else { (&mut *module, field.as_str()) };
        dest.push_str(&format!(
            "
impl {ty} {{
    #[doc(hidden)] #[inline]
    pub fn __bald_shared(&self) -> {shared} {{ {view}::{borrow}(&self.{member}) }}
}}
"
        ));
        if !cow {
            dest.push_str(&format!(
                "
impl {ty} {{
    #[doc(hidden)] #[inline]
    pub fn __bald_unique(&mut self) -> {unique} {{ {view}::{project}(&mut self.{member}) }}
}}
"
            ));
        }
        for rule in rules {
            let (tr, body) = match rule.as_str() {
                "AsRef" | "Borrow" | "AsMut" | "BorrowMut" => {
                    let mutable = rule.ends_with("Mut");
                    if mutable && cow {
                        continue;
                    }
                    let name = if rule.starts_with("As") {
                        if mutable { "as_mut" } else { "as_ref" }
                    } else if mutable {
                        "borrow_mut"
                    } else {
                        "borrow"
                    };
                    let signature = if mutable {
                        format!("(&mut self) -> {unique} {{ self.__bald_unique() }}")
                    } else {
                        format!("(&self) -> {shared} {{ self.__bald_shared() }}")
                    };
                    (f.carrier(rule), format!("#[inline] fn {name}{signature}"))
                }
                "core::fmt::Debug" | "core::fmt::Display" if cow => {
                    // Cow formats its active variant. The owner is
                    // permitted to format differently from a borrow.
                    if !f.vector.traits.contains(rule) {
                        continue;
                    }
                    let parts = f.carrier("CowParts");
                    (
                        format!("::{rule}"),
                        format!(
                            "
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
        match self.__bald_ref_parts() {{
            {parts}::Borrowed(v) => ::{rule}::fmt(&v, f),
            {parts}::Owned(v) => ::{rule}::fmt(v, f),
        }}
    }}"
                        ),
                    )
                }
                "core::fmt::Debug" | "core::fmt::Display" => (
                    format!("::{rule}"),
                    format!(
                        "
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
        ::{rule}::fmt(&self.__bald_shared(), f)
    }}"
                    ),
                ),
                "core::hash::Hash" => (
                    format!("::{rule}"),
                    "
    fn hash<H: ::core::hash::Hasher>(&self, state:&mut H) {
        ::core::hash::Hash::hash(&self.__bald_shared(),state)
    }"
                    .into(),
                ),
                "core::cmp::Eq" => (format!("::{rule}"), String::new()),
                "core::cmp::PartialEq" | "core::cmp::PartialOrd" | "core::cmp::Ord" => {
                    let (method, result) = match rule.as_str() {
                        "core::cmp::PartialEq" => ("eq", "bool"),
                        "core::cmp::PartialOrd" => ("partial_cmp", "Option<::core::cmp::Ordering>"),
                        _ => ("cmp", "::core::cmp::Ordering"),
                    };
                    (
                        format!("::{rule}"),
                        format!(
                            "
    fn {method}(&self, other:&Self) -> {result} {{
        ::{rule}::{method}(&self.__bald_shared(), &other.__bald_shared())
    }}"
                        ),
                    )
                }
                _ => continue,
            };
            root.push_str(&format!("\nimpl {tr} for {ty} {{ {body} }}\n"));
        }
    }
}

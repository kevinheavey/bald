//! The linear memory's import and export names in the output module.
use super::Requests as OutputRequests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Name<S> {
    Standard,
    Named(S),
}

impl<S: AsRef<str>> Name<S> {
    fn text(&self) -> &str {
        match self {
            Self::Standard => "memory",
            Self::Named(name) => name.as_ref(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Requests<'a> {
    import: Option<Name<&'a str>>,
    export: Option<Name<&'a str>>,
}

impl<'a> Requests<'a> {
    pub fn import(&mut self, name: Option<&'a str>) {
        select(&mut self.import, name);
    }

    pub fn export(&mut self, name: Option<&'a str>) {
        select(&mut self.export, name);
    }

    // Configuration runs before --version and before rejecting conflicting output kinds.
    pub(super) fn resolve(self, output: OutputRequests) -> Option<Interface<&'a str>> {
        if output.shared && self.export.is_some() {
            return None;
        }
        let import = self.import.or(output.shared.then_some(Name::Standard));
        let export = if output.relocatable { None } else { self.export };
        Some(Interface(match import {
            Some(source) => Binding::Imported { source, export },
            None if output.relocatable => Binding::PrivateDefinition,
            None => Binding::ExportedDefinition(export.unwrap_or(Name::Standard)),
        }))
    }
}

// LLD gives the last joined name priority over every bare spelling.
fn select<'a>(slot: &mut Option<Name<&'a str>>, name: Option<&'a str>) {
    if let Some(name) = name {
        *slot = Some(Name::Named(name));
    } else if slot.is_none() {
        *slot = Some(Name::Standard);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Binding<S> {
    PrivateDefinition,
    ExportedDefinition(Name<S>),
    Imported { source: Name<S>, export: Option<Name<S>> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interface<S>(Binding<S>);

impl<S> Default for Interface<S> {
    fn default() -> Self {
        Self(Binding::ExportedDefinition(Name::Standard))
    }
}

impl<S: AsRef<str>> Interface<S> {
    pub fn imported(&self) -> bool {
        matches!(self.0, Binding::Imported { .. })
    }

    pub fn import(&self) -> Option<(&str, &str)> {
        let Binding::Imported { source, .. } = &self.0 else { return None };
        let spec = source.text();
        Some(spec.split_once(',').unwrap_or(("env", spec)))
    }

    pub fn export(&self) -> Option<&str> {
        match &self.0 {
            Binding::PrivateDefinition => None,
            Binding::ExportedDefinition(name) => Some(name.text()),
            Binding::Imported { export, .. } => export.as_ref().map(Name::text),
        }
    }
}

impl Interface<&str> {
    pub fn into_owned(self) -> Interface<Box<str>> {
        fn own(name: Name<&str>) -> Name<Box<str>> {
            match name {
                Name::Standard => Name::Standard,
                Name::Named(name) => Name::Named(name.into()),
            }
        }
        Interface(match self.0 {
            Binding::PrivateDefinition => Binding::PrivateDefinition,
            Binding::ExportedDefinition(name) => Binding::ExportedDefinition(own(name)),
            Binding::Imported { source, export } => Binding::Imported { source: own(source), export: export.map(own) },
        })
    }
}

#[cfg(kani)]
mod proofs;

#[derive(Debug)]
enum Diagnostic {
    Literal(&'static str),
    Owned(String),
    Missing(&'static str),
    Context(String),
    Wrapped(String, Box<Diagnostic>),
}
type Result<T, E = Diagnostic> = core::result::Result<T, E>;
fn literal(s: &'static str) -> Diagnostic {
    Diagnostic::Literal(s)
}
fn msg(s: String) -> Diagnostic {
    Diagnostic::Owned(s)
}
trait Context<T> {
    fn context(self, s: &'static str) -> Result<T>;
    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T>;
}
impl<T> Context<T> for Option<T> {
    fn context(self, s: &'static str) -> Result<T> {
        self.ok_or(Diagnostic::Missing(s))
    }
    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T> {
        self.ok_or_else(|| Diagnostic::Context(f()))
    }
}

fn diagnostic(e: Diagnostic) -> Reply {
    let (code, message) = match e {
        Diagnostic::Literal(text) => (1, text.to_string()),
        Diagnostic::Owned(text) => (2, text),
        Diagnostic::Missing(text) => (3, text.to_string()),
        Diagnostic::Context(text) => (4, text),
        Diagnostic::Wrapped(_, _) => panic!("unexpected nested diagnostic"),
    };
    Reply { code, first: 0, second: 0, message, bytes: Vec::new() }
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Literal(s) | Self::Missing(s) => f.write_str(s),
            Self::Owned(s) | Self::Context(s) | Self::Wrapped(s, _) => f.write_str(s),
        }
    }
}

impl<T> Context<T> for Result<T> {
    fn context(self, s: &'static str) -> Result<T> {
        self.with_context(|| s.to_string())
    }
    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T> {
        self.map_err(|e| Diagnostic::Wrapped(f(), Box::new(e)))
    }
}

fn section_causes(mut error: Diagnostic) -> Vec<String> {
    let mut messages = Vec::new();
    while let Diagnostic::Wrapped(context, cause) = error {
        messages.push(context);
        error = *cause;
    }
    messages.push(error.to_string());
    messages
}

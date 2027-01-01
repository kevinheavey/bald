#[derive(Debug)]
enum Diagnostic {
    Literal(&'static str),
    Owned(String),
    Missing(&'static str),
    Context(String),
}
type Result<T> = core::result::Result<T, Diagnostic>;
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
    };
    Reply { code, first: 0, second: 0, message, bytes: Vec::new() }
}

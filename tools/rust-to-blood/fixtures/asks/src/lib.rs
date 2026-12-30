//! What a program asks the system: terminals and random bytes.
use std::fs::File;
use std::io::IsTerminal;

#[derive(Debug)]
pub enum Failed {
    Unknown(Box<str>),
    Entropy(getrandom::Error),
}

impl std::fmt::Display for Failed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unknown(style) => write!(f, "unknown: {style}"),
            Self::Entropy(error) => write!(f, "uuid: {error} ({:?})", error.raw_os_error()),
        }
    }
}

fn colors(always: bool) -> bool {
    always || std::io::stderr().is_terminal() && std::io::IsTerminal::is_terminal(&std::io::stdout())
}

fn id(style: &str) -> Result<Box<[u8; 16]>, Failed> {
    if style != "uuid" {
        return Err(Failed::Unknown(style.into()));
    }
    let mut bytes = Box::new([0; 16]);
    getrandom::fill(&mut bytes[..]).map_err(Failed::Entropy)?;
    Ok(bytes)
}

fn many(n: usize) -> Vec<u8> {
    let mut bytes = vec![0; n];
    getrandom::fill(&mut bytes).unwrap();
    bytes
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terminals() {
        // The tests' own streams go to a file or pipe.
        assert!(!colors(false) && colors(true));
        assert!(File::open("/dev/ptmx").unwrap().is_terminal());
        assert!(!File::open("/dev/null").unwrap().is_terminal());
    }

    #[test]
    fn random_bytes() {
        assert!(id("uuid").unwrap()[..] != id("uuid").unwrap()[..]);
        assert_eq!(id("no").err().unwrap().to_string(), "unknown: no");
        assert_eq!(format!("{:?}", id("no").err().unwrap()), "Unknown(\"no\")");
        let bytes = many(1000);
        assert!(bytes.chunks(100).all(|part| part.iter().any(|&b| b != 0)));
        assert!(many(0).is_empty());
    }
}

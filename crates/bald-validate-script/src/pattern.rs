//! Byte patterns for ELF section names and object basenames.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Atom {
    Star,
    Any,
    Byte(u8),
    Class { ranges: Vec<(u8, u8)>, invert: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Pattern(Vec<Atom>);

impl Pattern {
    pub fn parse(word: &str) -> Result<Self, String> {
        if word.is_empty() || word.len() > 1024 || word.contains(['(', ')', '{', '}', ':', ';', '"', '=', ',']) {
            return Err(format!("invalid script pattern {word:?}"));
        }
        let mut atoms = Vec::new();
        let mut bytes = word.bytes().peekable();
        while let Some(b) = bytes.next() {
            atoms.push(match b {
                b'*' if atoms.last() == Some(&Atom::Star) => continue,
                b'*' => Atom::Star,
                b'?' => Atom::Any,
                b'[' => {
                    let invert = bytes.next_if(|&c| matches!(c, b'!' | b'^')).is_some();
                    let mut ranges = Vec::new();
                    while bytes.next_if_eq(&b']').is_none() {
                        let first = bytes.next().ok_or("unclosed character class")?;
                        let last = if bytes.next_if_eq(&b'-').is_some() {
                            bytes.next().filter(|&v| v != b']' && v >= first).ok_or("invalid character range")?
                        } else {
                            first
                        };
                        ranges.push((first, last));
                    }
                    if ranges.is_empty() {
                        return Err("empty character class".into());
                    }
                    Atom::Class { ranges, invert }
                }
                b']' => return Err("unexpected ]".into()),
                _ => Atom::Byte(b),
            });
        }
        Ok(Self(atoms))
    }

    // Keep only the last star's retry point. No recursive backtracking.
    pub fn matches(&self, bytes: &[u8]) -> bool {
        let (mut i, mut j) = (0, 0);
        let mut star = None;
        while j < bytes.len() {
            let matched = match self.0.get(i) {
                Some(Atom::Star) => {
                    i += 1;
                    star = Some((i, j));
                    continue;
                }
                Some(Atom::Any) => true,
                Some(Atom::Byte(b)) => bytes[j] == *b,
                Some(Atom::Class { ranges, invert }) => {
                    ranges.iter().any(|&(a, b)| (a..=b).contains(&bytes[j])) != *invert
                }
                None => false,
            };
            if matched {
                i += 1;
                j += 1;
            } else if let Some((resume, start)) = &mut star {
                *start += 1;
                i = *resume;
                j = *start;
            } else {
                return false;
            }
        }
        self.0[i..].iter().all(|a| *a == Atom::Star)
    }
}

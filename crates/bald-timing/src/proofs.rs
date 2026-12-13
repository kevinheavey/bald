//! A reader for the subset of JSON string interiors emitted by the timer.
//! Consume one scalar at a time, rejecting raw controls and an early closing quote.

// A scalar sink for fmt::Write. At most six characters per escape.
// The published trace test checks the UTF-8 bytes for every scalar.
struct Buffer {
    data: [char; 24],
    len: usize,
}

impl std::fmt::Write for Buffer {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        for &b in s.as_bytes() {
            // The writer uses strings only for ASCII escape sequences.
            assert!(b.is_ascii());
            self.write_char(char::from(b))?;
        }
        Ok(())
    }

    fn write_char(&mut self, c: char) -> std::fmt::Result {
        self.data[self.len] = c;
        self.len += 1;
        Ok(())
    }
}

fn read(chars: &mut impl Iterator<Item = char>) -> char {
    match chars.next().unwrap() {
        '\\' => match chars.next().unwrap() {
            'n' => '\n',
            't' => '\t',
            '"' => '"',
            '\\' => '\\',
            'u' => {
                let mut value = 0;
                for _ in 0..4 {
                    value = 16 * value + chars.next().unwrap().to_digit(16).unwrap();
                }
                char::from_u32(value).unwrap()
            }
            _ => panic!("invalid escape"),
        },
        c => {
            assert!(c >= ' ' && c != '"');
            c
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn trace_name_round_trips() {
    let name: [char; 4] = kani::any();
    let mut escaped = Buffer { data: ['\0'; 24], len: 0 };
    super::json_escape(name, &mut escaped).unwrap();
    let mut chars = escaped.data[..escaped.len].iter().copied();
    for c in name {
        assert!(read(&mut chars) == c);
    }
    assert!(chars.next().is_none());
    kani::cover!(matches!(name, ['\0', char::MAX, '"', '\\']), "control, multibyte, quote and slash");
    kani::cover!(matches!(name, ['\t', '\n', '\u{80}', '\u{800}']), "short escapes and both other UTF-8 widths");
    kani::cover!(escaped.len == 24, "four hex escapes");
}

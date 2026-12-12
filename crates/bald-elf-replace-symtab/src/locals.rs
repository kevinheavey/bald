use super::{STT_FILE, STV_DEFAULT, Symbol, string};

/// One input's pending FILE marker and the only route to the local rows
/// while publishing that input. A global moved to the local table does
/// not consume a marker belonging to an input local.
pub(super) struct Input<'a> {
    rows: &'a mut Vec<Symbol>,
    strings: &'a [u8],
    added: &'a mut Vec<u8>,
    pending: Option<(usize, Symbol)>,
}

impl<'a> Input<'a> {
    pub(super) fn new(rows: &'a mut Vec<Symbol>, strings: &'a [u8], added: &'a mut Vec<u8>) -> Self {
        Self { rows, strings, added, pending: None }
    }

    pub(super) fn marker(&mut self, index: usize, symbol: Symbol) {
        self.pending = Some((index, symbol));
    }

    pub(super) fn name(&mut self, name: &[u8]) -> Result<u32, &'static str> {
        let offset = u32::try_from(self.strings.len() + self.added.len()).map_err(|_| ".strtab is too large")?;
        self.added.extend_from_slice(name);
        self.added.push(0);
        Ok(offset)
    }

    pub(super) fn localized(&mut self, global: Symbol) {
        self.rows.push(global);
    }

    pub(super) fn local<'s>(
        &mut self,
        name: &[u8],
        file_name: impl FnOnce(usize) -> &'s [u8],
        build: impl FnOnce(u32) -> Result<Symbol, &'static str>,
    ) -> Result<(), &'static str> {
        if let Some((file, mut marker)) = self.pending.take() {
            let file_name = file_name(file);
            if !self
                .rows
                .last()
                .is_some_and(|s| s.kind() == STT_FILE && string(self.strings, s.name) == Some(file_name))
            {
                marker.name = self.name(file_name)?;
                self.rows.push(marker);
            }
        }
        let mut entry = build(self.name(name)?)?;
        // Hidden output locals otherwise look like localized globals on the next patch.
        entry.other = STV_DEFAULT;
        self.rows.push(entry);
        Ok(())
    }
}

#[test]
fn markers_follow_only_surviving_input_locals() {
    let (mut rows, mut names) = (Vec::new(), Vec::new());
    let marker = Symbol { info: STT_FILE, ..Symbol::default() };
    Input::new(&mut rows, &[], &mut names).marker(0, marker);
    assert!(rows.is_empty());
    let mut output = Input::new(&mut rows, &[], &mut names);
    output.marker(1, marker);
    output.marker(2, marker);
    output.localized(Symbol::default());
    let build = |name| Ok(Symbol { name, other: 2, value: 17, ..Symbol::default() });
    output
        .local(
            b"x",
            |i| {
                assert_eq!(i, 2);
                b"src"
            },
            build,
        )
        .unwrap();
    output.local(b"y", |_| unreachable!(), build).unwrap();
    assert_eq!(names, b"src\0x\0y\0");
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[1].kind(), STT_FILE);
    assert_eq!((rows[2].name, rows[2].other, rows[2].value, rows[3].name), (4, STV_DEFAULT, 17, 6));
    rows.truncate(1);
    rows[0] = marker;
    names.clear();
    let mut same = Input::new(&mut rows, b"src\0", &mut names);
    same.marker(0, marker);
    same.local(b"z", |_| b"src", build).unwrap();
    assert_eq!(names, b"z\0");
    assert_eq!(rows.len(), 2);
}

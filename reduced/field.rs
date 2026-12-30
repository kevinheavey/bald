pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
}

pub fn short<R, T>(
    reader: &mut R,
    fields: impl for<'r> FnOnce(&'r mut R) -> (&'r [u8], &'r mut usize),
    general: impl FnOnce(&mut R) -> T,
    done: impl FnOnce(u8) -> T,
) -> T {
    let (bytes, pos) = fields(reader);
    if let Some(&b) = bytes.get(*pos)
        && b < 128
    {
        *pos += 1;
        return done(b);
    }
    general(reader)
}

fn slow(_: &mut Reader<'_>) -> u8 {
    0
}

pub fn read(reader: &mut Reader<'_>) -> u8 {
    short(reader, |r| (r.bytes, &mut r.pos), slow, |b| b)
}

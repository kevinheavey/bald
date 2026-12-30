pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
}

impl<'a> Reader<'a> {
    pub fn byte(&mut self) -> Result<u8, ()> {
        let &b = self.bytes.get(self.pos).ok_or(())?;
        self.pos += 1;
        Ok(b)
    }
    pub fn name(&mut self) -> Result<&'a [u8], ()> {
        let n = self.byte()? as usize;
        let s = self.bytes.get(self.pos..).ok_or(())?.get(..n).ok_or(())?;
        self.pos += n;
        Ok(s)
    }
}

pub fn symbols<'a>(bytes: &'a [u8]) -> Result<Vec<&'a [u8]>, ()> {
    let mut found = Vec::new();
    let mut reader = Reader { bytes, pos: 0 };
    while reader.pos < reader.bytes.len() {
        let id = reader.byte()?;
        let mut sub = Reader { bytes: reader.name()?, pos: 0 };
        if id != 8 {
            continue;
        }
        for _ in 0..sub.byte()? {
            if let [0, flags, ..] = sub.bytes[sub.pos..]
                && flags & 0x90 == 0
                && flags & 3 != 2
            {
                sub.pos += 2;
                sub.byte()?;
                found.push(sub.name()?);
                continue;
            }
            let kind = sub.byte()?;
            let flags = sub.byte()?;
            let undefined = flags & 0x10 != 0;
            let name = match kind {
                0 | 2 | 4 | 5 => {
                    sub.byte()?;
                    if !undefined || flags & 0x40 != 0 { Some(sub.name()?) } else { None }
                }
                1 => {
                    let name = sub.name()?;
                    if !undefined {
                        if flags & 3 != 3 {
                            sub.byte()?;
                            sub.byte()?;
                        }
                        sub.byte()?;
                        if flags & 3 == 3 {
                            sub.byte()?;
                        }
                    }
                    Some(name)
                }
                3 => {
                    sub.byte()?;
                    None
                }
                _ => return Err(()),
            };
            if !undefined && flags & 3 != 2 && kind != 3 {
                found.push(name.ok_or(())?);
            }
        }
    }
    Ok(found)
}

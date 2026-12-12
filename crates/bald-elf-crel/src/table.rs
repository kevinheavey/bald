/// A validated header and its original record stream.
#[derive(Clone, Copy)]
pub struct CrelTable<'a> {
    bytes: &'a [u8],
    header: u64,
    pos: usize,
}

pub struct ExplicitAddends<'a>(CrelTable<'a>);
impl ExplicitAddends<'_> {
    pub fn decode(self) -> Result<Vec<Rela>> {
        self.0.decode()
    }
}

pub struct InitializedRows<'a, T> {
    pub rows: &'a [T],
    pub maximum: u32,
}
pub enum CompactDecode<T> {
    Complete(T),
    NeedsFull,
}

impl<'a> CrelTable<'a> {
    #[inline(always)]
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        let table = Self::header(bytes)?;
        // Every record needs a byte. Bound the count before allocating.
        if table.count() > bytes.len() - table.pos {
            return Err(Malformed::TruncatedRecords.into());
        }
        Ok(table)
    }

    // Callers with preallocated storage already check the declared count
    // against its length. The loop checks each record as it consumes it.
    #[inline(always)]
    fn header(bytes: &'a [u8]) -> Result<Self> {
        let mut pos = 0;
        let header = leb::<false>(bytes, &mut pos)?;
        usize::try_from(header >> 3).map_err(|e| int_context(e, "CREL count exceeds address space"))?;
        Ok(Self { bytes, header, pos })
    }
    pub fn count(self) -> usize {
        (self.header >> 3) as usize
    }
    pub fn explicit(self) -> Option<ExplicitAddends<'a>> {
        (self.header & 4 != 0).then_some(ExplicitAddends(self))
    }

    #[inline(always)]
    pub fn full<'o>(self, out: &'o mut [MaybeUninit<Rela>]) -> Result<InitializedRows<'o, Rela>> {
        if self.count() != out.len() {
            return Err(Malformed::CountChanged.into());
        }
        let maximum = decode_records(self.bytes, self.pos, self.header, out, Ok)?;
        // SAFETY: decode_records wrote every slot before success.
        let rows = unsafe { out.assume_init_ref() };
        Ok(InitializedRows { rows, maximum })
    }
    #[inline(always)]
    pub fn compact<'o>(
        self,
        out: &'o mut [MaybeUninit<CompactRela>],
    ) -> Result<CompactDecode<InitializedRows<'o, CompactRela>>> {
        let Some(maximum) = self.fill_compact(out)? else { return Ok(CompactDecode::NeedsFull) };
        // SAFETY: only a complete fill returns a maximum.
        let rows = unsafe { out.assume_init_ref() };
        Ok(CompactDecode::Complete(InitializedRows { rows, maximum }))
    }

    #[inline(always)]
    fn fill_compact(self, out: &mut [MaybeUninit<CompactRela>]) -> Result<Option<u32>> {
        if self.count() != out.len() {
            return Err(Malformed::CountChanged.into());
        }
        Self::compact_rows(self.bytes, self.pos, self.header, out)
    }

    // Keep the large record loop out of the caller while passing the cursor
    // and header by value. Inlining it here slowed small-delta CREL tables.
    #[inline(never)]
    fn compact_rows(
        bytes: &[u8],
        pos: usize,
        header: u64,
        out: &mut [MaybeUninit<CompactRela>],
    ) -> Result<Option<u32>> {
        match decode_records(bytes, pos, header, out, |record| CompactRela::encode(record).ok_or(Malformed::WideRecord))
        {
            Ok(maximum) => Ok(Some(maximum)),
            Err(Malformed::WideRecord) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    pub fn compact_vec(self, buffer: &mut Vec<CompactRela>) -> Result<CompactDecode<()>> {
        buffer.clear();
        buffer.reserve(self.count());
        match self.compact(&mut buffer.spare_capacity_mut()[..self.count()])? {
            CompactDecode::Complete(_) => {
                // SAFETY: the complete prefix of exactly count rows was initialized.
                unsafe { buffer.set_len(self.count()) };
                Ok(CompactDecode::Complete(()))
            }
            CompactDecode::NeedsFull => Ok(CompactDecode::NeedsFull),
        }
    }
    pub fn full_vec(self, buffer: &mut Vec<Rela>) -> Result<()> {
        buffer.clear();
        buffer.reserve(self.count());
        self.full(&mut buffer.spare_capacity_mut()[..self.count()])?;
        // SAFETY: full initialized the entire requested prefix.
        unsafe { buffer.set_len(self.count()) };
        Ok(())
    }
    pub fn decode(self) -> Result<Vec<Rela>> {
        let mut rows = Vec::with_capacity(self.count());
        self.full_vec(&mut rows)?;
        Ok(rows)
    }
}

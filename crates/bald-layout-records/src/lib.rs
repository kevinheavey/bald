use bald_layout_merge_types::OutputSectionId;

pub mod relr;

/// One merged GNU property, including the 16-byte AArch64 PAuth core identity.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GnuProperty {
    pub kind: u32,
    value: u32,
    upper: u32,
    payload: Payload,
    /// Second 64-bit payload word for AArch64 PAuth core info.
    tail: u64,
}

// Keep the wire size in the existing 32-bit field and the derived sort
// order unchanged. Only constructors can select the payload width.
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Payload {
    Empty = 0,
    Word = 4,
    Wide = 8,
    Pair = 16,
}

impl GnuProperty {
    #[inline]
    pub const fn empty(kind: u32) -> Self {
        Self { kind, value: 0, upper: 0, payload: Payload::Empty, tail: 0 }
    }

    #[inline]
    pub const fn wide(kind: u32, value: u64) -> Self {
        Self { kind, value: value as u32, upper: (value >> 32) as u32, payload: Payload::Wide, tail: 0 }
    }

    /// Keep the full maximum during merging, even when writing ELF32.
    pub const fn stack(value: u64, elf32: bool) -> Self {
        let mut property = Self::wide(1, value);
        if elf32 {
            property.payload = Payload::Word;
        }
        property
    }

    #[inline]
    pub const fn pair(kind: u32, first: u64, second: u64) -> Self {
        Self { payload: Payload::Pair, tail: second, ..Self::wide(kind, first) }
    }

    #[inline]
    pub const fn payload_size(&self) -> u32 {
        self.payload as u32
    }

    #[inline]
    pub const fn first(&self) -> u64 {
        (self.upper as u64) << 32 | self.value as u64
    }

    #[inline]
    pub const fn words(&self) -> Option<(u64, u64)> {
        if matches!(self.payload, Payload::Pair) { Some((self.first(), self.tail)) } else { None }
    }

    #[inline]
    pub const fn new(kind: u32, value: u32) -> Self {
        Self { kind, value, upper: 0, payload: Payload::Word, tail: 0 }
    }

    /// Encode the record into its class-aligned, zero-padded output slice.
    pub fn encode_into(&self, out: &mut [u8], big: bool) {
        out.fill(0);
        let word = |value: u32| {
            if big { value.to_be_bytes() } else { value.to_le_bytes() }
        };
        out[..4].copy_from_slice(&word(self.kind));
        out[4..8].copy_from_slice(&word(self.payload_size()));
        let wide = |value: u64| if big { value.to_be_bytes() } else { value.to_le_bytes() };
        match self.payload {
            Payload::Empty => {}
            Payload::Word => out[8..12].copy_from_slice(&word(self.value)),
            Payload::Wide => out[8..16].copy_from_slice(&wide(self.first())),
            Payload::Pair => {
                out[8..16].copy_from_slice(&wide(self.first()));
                out[16..24].copy_from_slice(&wide(self.tail));
            }
        }
    }

    pub fn encoded_size(&self, elf32: bool) -> u64 {
        8 + u64::from(self.payload_size()).next_multiple_of(if elf32 { 4 } else { 8 })
    }
}

const _: [(); 24] = [(); std::mem::size_of::<GnuProperty>()];

/// One AArch64 range-extension veneer and its final branch target.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Veneer {
    pub address: u64,
    pub target: u64,
    /// The index of the output section holding it, or `u32::MAX` for the
    /// executable one at `address`. OVERLAY members share addresses, so a
    /// veneer in one is found by its section.
    section: u32,
}

impl Veneer {
    #[inline]
    pub const fn new(address: u64, target: u64) -> Self {
        Self { address, target, section: u32::MAX }
    }

    /// None selects the executable section containing this address.
    #[inline]
    pub const fn section(&self) -> Option<OutputSectionId> {
        if self.section == u32::MAX { None } else { Some(OutputSectionId::from_u32(self.section)) }
    }

    /// This veneer, held by output section `section`.
    ///
    /// # Panics
    /// If the index cannot be represented separately from the absent marker.
    #[inline]
    #[must_use]
    pub const fn in_section(self, section: OutputSectionId) -> Self {
        assert!(section.get() != u32::MAX, "veneer section index is not representable");
        Self { section: section.get(), ..self }
    }
}

const _: [(); 24] = [(); std::mem::size_of::<Veneer>()];

/// One contiguous run of ELF note sections emitted as a PT_NOTE segment.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteSegment {
    pub offset: u64,
    pub address: u64,
    pub size: u64,
    pub align: u64,
}

impl NoteSegment {
    #[inline]
    pub const fn new(offset: u64, address: u64, size: u64, align: u64) -> Self {
        Self { offset, address, size, align }
    }
}

const _: [(); 32] = [(); std::mem::size_of::<NoteSegment>()];

/// A name a changed object defines in the image now.
#[derive(Clone, Copy, Debug)]
pub struct Pinned {
    pub address: u64,
    /// The bytes from there to the end of the section that holds it.
    pub room: u64,
    pub function: bool,
    pub size: u64,
    /// Its definition is weak: one of several a link chooses among.
    pub weak: bool,
    /// Its definition's own visibility, where the records keep it.
    pub visibility: Option<u8>,
    /// Its address is other sections' too, as identical code folding left
    /// it: a definition laid out again goes elsewhere, with no jump from here.
    pub shared: bool,
}

/// The public address and any formerly pinned entry whose users must be adopted.
pub struct Entry {
    pub address: u64,
    pub room: u64,
    pub shared: bool,
    pub retired: Option<(u64, u64)>,
}

impl Pinned {
    /// Names of a retained function, including a new alias, share its entry.
    /// A re-laid TLS template gets a fresh address through its separate closure.
    #[inline(always)]
    pub fn publish<'a>(
        pin: Option<&'a Self>,
        alias: impl FnOnce() -> Option<&'a Self>,
        goes: bool,
        afresh: bool,
        placed: (u64, u64),
    ) -> Entry {
        let retired = pin.filter(|_| goes).map(|p| (p.address, if p.shared { 0 } else { p.room }));
        let kept = pin.or_else(alias).filter(|_| !goes && !afresh);
        let (address, room) = kept.map_or(placed, |p| (p.address, p.room));
        Entry { address, room, shared: kept.is_some_and(|p| p.shared), retired }
    }
}

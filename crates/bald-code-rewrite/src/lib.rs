use bald_failure::Failure;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    X64,
    Arm64,
}
impl Kind {
    pub const fn pad(self) -> [u8; 4] {
        match self {
            Self::X64 => [0xf3, 0x0f, 0x1e, 0xfa],
            Self::Arm64 => [0x5f, 0x24, 0x03, 0xd5],
        }
    }
    pub const fn nop(self) -> [u8; 4] {
        match self {
            Self::X64 => [0x0f, 0x1f, 0x40, 0],
            Self::Arm64 => [0x1f, 0x20, 0x03, 0xd5],
        }
    }
}
pub struct LandingPads {
    /// Output coordinates; false means the source no longer contains a full pad.
    sites: Vec<(u64, bool)>,
    kind: Kind,
    observed: bald_par::Once<Vec<[u8; 4]>>,
}
impl LandingPads {
    pub fn new(kind: Kind, sites: Vec<(u64, bool)>) -> Self {
        Self { sites, kind, observed: bald_par::Once::new() }
    }
    pub fn kind(&self) -> Kind {
        self.kind
    }
    pub fn sites(&self) -> &[(u64, bool)] {
        &self.sites
    }
    pub fn observed(&self) -> Option<&[[u8; 4]]> {
        self.observed.get().map(Vec::as_slice)
    }

    /// Observe every group before any group transforms its overlapping aliases.
    pub fn observe(&self, image: &[u8]) -> Result<(), Failure> {
        if self.observed.get().is_some() {
            return Err(Failure::Unproven);
        }
        let mut observed = Vec::with_capacity(self.sites.len());
        for &(offset, _) in &self.sites {
            let at = usize::try_from(offset).map_err(|_| Failure::DoesNotFit)?;
            observed.push(
                image
                    .get(at..at.checked_add(4).ok_or(Failure::DoesNotFit)?)
                    .ok_or(Failure::Unproven)?
                    .try_into()
                    .map_err(|_| Failure::DoesNotFit)?,
            );
        }
        self.observed.set(observed).map_err(|_| Failure::Unproven)
    }
    /// The caller validates code ownership and stages the image first.
    pub fn apply_observed(&self, image: &mut [u8]) -> Result<(), Failure> {
        let observed = self.observed.get().ok_or(Failure::Unproven)?;
        for (&(offset, enabled), raw) in self.sites.iter().zip(observed) {
            if enabled && *raw == self.kind.pad() {
                let at = usize::try_from(offset).map_err(|_| Failure::DoesNotFit)?;
                image
                    .get_mut(at..at.checked_add(4).ok_or(Failure::DoesNotFit)?)
                    .ok_or(Failure::Unproven)?
                    .copy_from_slice(&self.kind.nop());
            }
        }
        Ok(())
    }
    pub fn apply(&self, image: &mut [u8]) -> Result<(), Failure> {
        self.observe(image)?;
        self.apply_observed(image)
    }
}

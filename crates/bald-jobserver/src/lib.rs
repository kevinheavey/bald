//! Take part in an enclosing build's GNU jobserver. A link already owns its
//! recipe's slot; each further worker waits until the link holds a token for
//! it. Tokens are taken as the build frees them, so a link started while the
//! build is saturated widens as soon as slots return, and they go back to the
//! build when the link's parallel work ends.
#[cfg(target_os = "linux")]
mod linux;

/// Tokens held for this link's workers. Dropping returns them to the build
/// and admits every worker.
pub struct JobSlots {
    #[cfg(target_os = "linux")]
    inner: linux::Slots,
}

impl JobSlots {
    /// Gate this process's later worker pools on the inherited jobserver.
    /// None when there is no usable jobserver; sizing is then unchanged.
    pub fn join_build() -> Option<Self> {
        #[cfg(target_os = "linux")]
        {
            linux::Slots::join_build().map(|inner| Self { inner })
        }
        #[cfg(not(target_os = "linux"))]
        {
            None
        }
    }

    /// Tokens held now.
    pub fn held(&self) -> usize {
        #[cfg(target_os = "linux")]
        {
            self.inner.held()
        }
        #[cfg(not(target_os = "linux"))]
        {
            0
        }
    }
}

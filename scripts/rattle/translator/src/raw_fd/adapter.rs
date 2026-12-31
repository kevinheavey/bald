#[doc(hidden)]
#[repr(transparent)]
pub(crate) struct __BaldRawFd(::std::os::fd::RawFd);
impl ::std::os::fd::IntoRawFd for __BaldRawFd {
    #[inline(always)]
    fn into_raw_fd(self) -> ::std::os::fd::RawFd {
        self.0
    }
}

// Rust keeps the allocation and dynamic type of a panic. In Rattle the
// error arm is unreachable, since a panicking thread aborts the process.
type Payload = ::std::boxed::Box<dyn ::core::any::Any + ::core::marker::Send + 'static>;

pub trait IntoPayload {
    fn payload(self) -> Payload;
}

impl IntoPayload for Payload {
    #[inline(always)]
    fn payload(self) -> Payload {
        self
    }
}

impl IntoPayload for ::core::convert::Infallible {
    #[inline(always)]
    fn payload(self) -> Payload {
        match self {}
    }
}

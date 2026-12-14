//! Last checked image for layouts with retired ranges and forwarding jumps.
use bald_validate_elf::{Elf, ReadError, parse};
use bald_validate_placement::forward::Forwarders;
use std::borrow::Cow;

pub struct Prior<'a> {
    pub elf: Elf<'a>,
    pub bytes: &'a [u8],
    pub forwarding: Forwarders,
}

#[derive(Default)]
pub struct History(Option<(Vec<u8>, Forwarders)>);

impl History {
    /// Replace the predecessor only after all checks have succeeded.
    pub fn advance<T, E: From<ReadError>>(
        &mut self,
        image: Cow<'_, [u8]>,
        check: impl FnOnce(&[u8], Option<&Prior<'_>>) -> Result<(T, Forwarders), E>,
    ) -> Result<T, E> {
        let Some((bytes, forwarding)) = &mut self.0 else {
            let (result, next) = check(&image, None)?;
            self.0 = Some((image.into_owned(), next));
            return Ok(result);
        };
        let prior = Prior { elf: parse(bytes)?, bytes, forwarding: std::mem::take(forwarding) };
        match check(&image, Some(&prior)) {
            Ok((result, next)) => {
                self.0 = Some((image.into_owned(), next));
                Ok(result)
            }
            Err(error) => {
                *forwarding = prior.forwarding;
                Err(error)
            }
        }
    }
}

//! Last checked image for layouts with retired ranges and forwarding jumps.
use bald_validate_elf::{Elf, ReadError, parse_companion};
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
        let prior = Prior { elf: parse_companion(bytes)?, bytes, forwarding: std::mem::take(forwarding) };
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

/// Packed GNU links need the original object slots as well as the last
/// verified unwind bytes. Publish both only after the same check succeeds.
#[derive(Default)]
pub struct Captured {
    images: History,
    packed: Option<Box<super::Baseline>>,
}

impl Captured {
    pub fn advance<T, E: From<ReadError>>(
        &mut self,
        cmd: &bald_validate_invocation::Invocation,
        image: &[u8],
        packed: bool,
        check: impl FnOnce(Option<&Prior<'_>>, Option<super::Pass<'_>>) -> Result<(T, Forwarders), E>,
    ) -> Result<T, E> {
        self.images.advance(image.into(), |_, prior| {
            if prior.is_some() && packed != self.packed.is_some() {
                return Err(ReadError::Unsupported("changed static CRT layout".into()).into());
            }
            if !packed {
                return check(prior, None);
            }
            if let Some(old) = &mut self.packed {
                return old.advance(cmd, |step| check(prior, Some(super::Pass::Edit(step))));
            }
            let mut saved = None;
            let result = check(None, Some(super::Pass::Start(cmd, &mut saved)))?;
            let baseline = saved.ok_or_else(|| ReadError::from("missing initial CRT layout"))?;
            self.packed = Some(Box::new(baseline));
            Ok(result)
        })
    }
}

#![feature(register_tool)]
#![register_tool(charon)]
pub trait Context<T> { fn context(self, message: &'static str) -> Result<T, u32>; }
#[charon::opaque] fn note(_: &'static str) -> u32 { 3 }
impl<T> Context<T> for Option<T> { fn context(self, message: &'static str) -> Result<T, u32> { match self { Some(x) => Ok(x), None => Err(note(message)) } } }
pub fn both(file: &mut [u8], at: Option<usize>) -> Result<(), u32> {
    let at = at.context("a")?;
    let part = file.get_mut(at..at + 2).context("b")?;
    part[0] = 1;
    Ok(())
}
#[charon::opaque] pub fn wrap<T>(x: Option<T>) -> Result<T, u32> { x.ok_or(3) }
pub fn foreign(file: &mut [u8], at: Option<usize>) -> Result<(), u32> {
    let at = wrap(at)?;
    let part = wrap(file.get_mut(at))?;
    *part = 1;
    Ok(())
}

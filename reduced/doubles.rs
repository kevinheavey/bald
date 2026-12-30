/// Each optional part doubles all that comes after it.
pub fn read(parts: &[Option<u8>; 8]) -> Result<u32, ()> {
    let mut sum = 0u32;
    if let Some(x) = parts[0] { sum = sum.checked_add(x as u32).ok_or(())?; }
    if let Some(x) = parts[1] { sum = sum.checked_add(x as u32).ok_or(())?; }
    if let Some(x) = parts[2] { sum = sum.checked_add(x as u32).ok_or(())?; }
    if let Some(x) = parts[3] { sum = sum.checked_add(x as u32).ok_or(())?; }
    if let Some(x) = parts[4] { sum = sum.checked_add(x as u32).ok_or(())?; }
    if let Some(x) = parts[5] { sum = sum.checked_add(x as u32).ok_or(())?; }
    Ok(sum)
}

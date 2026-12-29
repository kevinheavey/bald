//! Functions that give a `Result<&mut T, E>`, with `?`.
#[derive(Debug, PartialEq)]
pub enum Failure {
    Outside(usize),
    Odd,
}

impl From<Failure> for String {
    fn from(_: Failure) -> Self {
        "failure".to_owned()
    }
}

fn field<const N: usize>(file: &mut [u8], offset: usize) -> Result<&mut [u8; N], Failure> {
    let Some(tail) = file.get_mut(offset..) else { return Err(Failure::Outside(offset)) };
    match tail.first_chunk_mut::<N>() {
        Some(field) => Ok(field),
        None => Err(Failure::Outside(N)),
    }
}

fn word(file: &mut [u8], at: usize) -> Result<&mut [u8], Failure> {
    even(at)?;
    at.checked_add(4).and_then(|end| file.get_mut(at..end)).ok_or_else(|| Failure::Outside(at))
}

fn even(at: usize) -> Result<(), Failure> {
    if at.is_multiple_of(2) { Ok(()) } else { Err(Failure::Odd) }
}

fn add(field: &mut [u8; 2], by: u8) -> Result<(), Failure> {
    field[1] += by;
    if by == 9 { Err(Failure::Odd) } else { Ok(()) }
}

fn jump(value: u32, at: usize) -> Result<([u8; 5], usize), Failure> {
    let mut bytes = [1u8; 5];
    *field::<4>(&mut bytes, at)? = value.to_le_bytes();
    bytes[0] += 1;
    Ok((bytes, 4))
}

fn both(file: &mut [u8], at: usize, by: u8) -> Result<u8, Failure> {
    let first = field::<2>(file, at)?;
    first[0] = 7;
    add(first, by)?;
    add(field(file, at + 1)?, 1)?;
    let word = word(file, at)?;
    word[3] = word[0] + word[1];
    Ok(file[at + 3])
}

#[test]
fn a_field_that_is_there() {
    assert_eq!(jump(0x0403_0201, 1), Ok(([2, 1, 2, 3, 4], 4)));
    assert_eq!(jump(0x0403_0201, 0), Ok(([2, 2, 3, 4, 1], 4)));
    let mut file = [0, 1, 2, 3, 4, 5, 6];
    assert_eq!(both(&mut file, 2, 5), Ok(15));
    assert_eq!(file, [0, 1, 7, 8, 5, 15, 6]);
}

#[test]
fn a_field_that_is_not() {
    assert_eq!((jump(1, 2), jump(1, 6)), (Err(Failure::Outside(4)), Err(Failure::Outside(6))));
    let mut file = [0; 6];
    // What was written before the error stays.
    assert_eq!((both(&mut file, 2, 9), file), (Err(Failure::Odd), [0, 0, 7, 9, 0, 0]));
    assert_eq!((both(&mut file, 1, 1), file), (Err(Failure::Odd), [0, 7, 8, 10, 0, 0]));
    assert_eq!((both(&mut file, 4, 1), file), (Err(Failure::Outside(2)), [0, 7, 8, 10, 7, 1]));
}

fn first(file: &mut [u8]) -> u8 {
    if let Some(two) = file.first_chunk_mut::<2>() {
        two[0] = 3;
        two[1] = two[0] + 1;
    }
    match file.first_chunk_mut::<3>() {
        Some(three) => three.swap(0, 2),
        None => return 100,
    }
    file.first().copied().unwrap_or(0)
}

#[test]
fn a_chunk() {
    let (mut one, mut two, mut four) = ([1], [1, 1], [1, 1, 9, 1]);
    assert_eq!((first(&mut one), first(&mut two), first(&mut four)), (100, 100, 9));
    assert_eq!((one, two, four), ([1], [3, 4], [9, 4, 3, 1]));
}

// Refused: the error is converted, or one of two places returned early.
pub fn converted(file: &mut [u8]) -> Result<(), String> {
    word(file, 0)?[0] = 1;
    Ok(())
}

fn either(file: &mut [u8], at: usize) -> Result<&mut u8, Failure> {
    if at == 0 {
        return Ok(&mut file[0]);
    }
    file.get_mut(at).ok_or(Failure::Odd)
}

pub fn early(file: &mut [u8], at: usize) -> Result<(), Failure> {
    *either(file, at)? = 1;
    Ok(())
}

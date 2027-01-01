//! Public byte-view control with no foreign library. The transparent
//! slice, vector owner and binary comparison macro are supplied by the
//! independent `wire` test package.
use wire::{Buffer, Packet};

fn identity(bytes: &[u8]) -> &Packet {
    Packet::read(bytes)
}

fn transfer(bytes: Box<[u8]>) -> Box<[u8]> {
    let parcel: Box<Packet> = Packet::wrap(bytes);
    Packet::unpack(parcel)
}

fn edit(data: &mut [u8]) {
    let view = Packet::edit(data);
    let slice: &mut [u8] = view.as_mut();
    if !slice.is_empty() {
        slice[0] ^= 0x80;
    }
}

fn check(input: &[u8]) -> usize {
    let packet = identity(input);
    assert!(packet == input);
    assert!(input == packet);
    let stored = wire::search(packet);
    assert_eq!(stored.as_ptr(), input.as_ptr());
    let first = packet.to_owned().take();
    let mut target = Buffer::make(Vec::new());
    ToOwned::clone_into(packet, &mut target);
    let mut second = target.take();
    assert_eq!(first.as_slice(), stored);
    assert_eq!(second.as_slice(), stored);
    if !input.is_empty() {
        assert_ne!(first.as_ptr(), second.as_ptr());
        assert_ne!(first.as_ptr(), input.as_ptr());
    }
    edit(&mut second);
    let changed = Packet::read(&second);
    assert_eq!(changed == input, input.is_empty());
    let boxed = second.into_boxed_slice();
    let address = boxed.as_ptr();
    let result = transfer(boxed);
    assert_eq!(result.as_ptr(), address);
    assert_eq!(result.len(), input.len());
    if !input.is_empty() {
        assert_eq!(result[0], input[0] ^ 0x80);
    }
    result.len()
}

fn main() {
    // Empty literals and empty copies have the byte-aligned address.
    // Empty subranges and cleared owners can point into live storage.
    let literals: &[&[u8]] = &[b"", &[], b"".as_slice(), (&[]).as_slice()];
    let copied = <Box<[u8]> as From<&[u8]>>::from(literals[0]);
    for literal in literals {
        assert_eq!(identity(literal).raw().as_ptr(), copied.as_ptr());
    }
    let backing = [42u8, 0xff];
    let head = identity(&backing[..0]);
    let tail = identity(&backing[2..]);
    assert_eq!(head.raw().as_ptr(), backing.as_ptr());
    assert_ne!(head.raw().as_ptr(), tail.raw().as_ptr());
    let reserved = Vec::<u8>::with_capacity(11);
    assert_eq!(identity(&reserved).raw().as_ptr(), reserved.as_ptr());
    assert_ne!(identity(&reserved).raw().as_ptr(), copied.as_ptr());
    let mut n = 0;
    let mut total = 0;
    for i in 0..=255u8 {
        let data = [i, 0, 0xff, b'a', i ^ 0xff];
        for offset in 0..=data.len() {
            total += check(&data[offset..]);
            n += 1;
        }
    }
    println!("{n} {total}");
}

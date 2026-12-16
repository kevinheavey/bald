use super::Room;

#[kani::proof]
fn a_room_has_a_representable_exclusive_end() {
    let (start, size): (u64, u64) = kani::any();
    let room = Room::new(start, size);
    let end = u128::from(start) + u128::from(size);
    assert_eq!(room.is_some(), end <= u128::from(u64::MAX));
    if let Some(room) = room {
        assert_eq!((room.start, room.size), (start, size));
    }
}

fn check_placement(room: Room, size: u64, aligned: u128, placed: Option<(u64, Room)>) {
    let limit = u128::from(room.start) + u128::from(room.size);
    let end = aligned + u128::from(size);
    assert_eq!(placed.is_some(), end <= limit);
    if let Some((at, tail)) = placed {
        assert_eq!(u128::from(at), aligned);
        assert!(at >= room.start);
        assert_eq!(u128::from(tail.start), end);
        assert_eq!(u128::from(tail.start) + u128::from(tail.size), limit);
    }
}

#[kani::proof]
fn every_power_of_two_alignment_returns_exactly_the_fitting_suffix() {
    let (start, room, size): (u64, u64, u64) = kani::any();
    let Some(room) = Room::new(start, room) else { return };
    let exponent = kani::any::<u8>();
    kani::assume(exponent < 64);
    let align = 1u64 << exponent;
    let mask = u128::from(align - 1);
    check_placement(
        room,
        size,
        (u128::from(start) + mask) & !mask,
        room.place(size, std::num::NonZeroU64::new(align).unwrap()),
    );
}

#[kani::proof]
fn splitting_accepts_exactly_the_padding_and_size_that_fit() {
    let (start, room, size, padding): (u64, u64, u64, u64) = kani::any();
    let Some(room) = Room::new(start, room) else { return };
    check_placement(room, size, u128::from(start) + u128::from(padding), room.split(size, padding));
}

#[kani::proof]
fn any_valid_remainder_advances_to_the_nearest_multiple() {
    let (align, rem): (u64, u64) = kani::any();
    kani::assume(rem < align);
    let padding = super::padding_needed(rem, std::num::NonZeroU64::new(align).unwrap());
    assert!(padding < align);
    let offset = u128::from(rem) + u128::from(padding);
    assert_eq!(offset, if rem == 0 { 0 } else { u128::from(align) });
}

#[kani::proof]
fn small_alignments_match_widened_division() {
    let (start, align): (u8, u8) = kani::any();
    let (start, align) = (u64::from(start), u64::from(align.max(1)));
    let (room, size): (u64, u64) = kani::any();
    let Some(room) = Room::new(start, room) else { return };
    let aligned = u128::from(start).div_ceil(u128::from(align)) * u128::from(align);
    check_placement(room, size, aligned, room.place(size, std::num::NonZeroU64::new(align).unwrap()));
}

#[kani::proof]
fn two_placements_from_the_same_room_cannot_overlap() {
    let (start, capacity): (u64, u64) = kani::any();
    let Some(room) = Room::new(start, capacity) else { return };
    let (first_size, first_pad, second_size, second_pad): (u64, u64, u64, u64) = kani::any();
    let Some((first, tail)) = room.split(first_size, first_pad) else { return };
    let Some((second, rest)) = tail.split(second_size, second_pad) else { return };
    assert!(start <= first);
    assert!(u128::from(first) + u128::from(first_size) <= u128::from(second));
    assert_eq!(u128::from(second) + u128::from(second_size), u128::from(rest.start));
    assert_eq!(u128::from(rest.start) + u128::from(rest.size), u128::from(start) + u128::from(capacity));
}

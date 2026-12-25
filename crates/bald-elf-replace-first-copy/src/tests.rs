use super::{Unknown, any_before, first};

#[test]
fn the_first_wins_and_a_gap_is_no_answer() {
    let of = |places: &'static [Option<u32>]| move |a: usize, b: usize| places[a].zip(places[b]).map(|(a, b)| a < b);
    assert_eq!(first(0, of(&[])), Ok(0));
    assert_eq!(first(4, of(&[Some(5), Some(2), Some(9), Some(4)])), Ok(1));
    assert_eq!(first(3, of(&[Some(5), None, Some(1)])), Err(Unknown));
    let told = |orders: &'static [Option<bool>]| any_before(orders.len(), |i| orders[i]);
    assert_eq!(told(&[]), Ok(false));
    assert_eq!(told(&[Some(false), Some(false)]), Ok(false));
    assert_eq!(told(&[None, Some(true)]), Ok(true));
    assert_eq!(told(&[Some(false), None]), Err(Unknown));
}

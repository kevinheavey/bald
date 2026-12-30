//! Two items of a list that both can change.

pub fn joined(lists: &mut [Vec<u8>], i: usize, j: usize) -> usize {
    let [a, b] = lists.get_disjoint_mut([i, j]).expect("two that differ");
    a.extend_from_slice(b"-");
    a.extend_from_slice(b);
    b.push(b'!');
    let n = a.len();
    lists.iter().map(|l| l.len()).sum::<usize>() * 100 + n
}

pub fn swapped(numbers: &mut Vec<u32>, i: usize, j: usize) {
    for k in 0..2 {
        let [a, b] = numbers.get_disjoint_mut([i + k, j + k]).unwrap();
        std::mem::swap(a, b);
        *a += 1;
        if k == 1 {
            return;
        }
        *b += 10;
    }
}

pub fn views<'a>(lists: &mut [Vec<&'a str>], i: usize, j: usize) {
    let [a, b] = lists.get_disjoint_mut([i, j]).unwrap();
    a.append(b);
}

pub fn three(numbers: &mut [u32]) {
    let [a, _, c] = numbers.get_disjoint_mut([0, 1, 2]).unwrap();
    *a = *c;
}

#[test]
fn joins() {
    let mut lists = vec![b"ab".to_vec(), vec![], b"cde".to_vec()];
    assert_eq!(joined(&mut lists, 0, 2), 1006);
    assert_eq!(lists, [b"ab-cde".to_vec(), vec![], b"cde!".to_vec()]);
}

#[test]
#[should_panic(expected = "two that differ: OverlappingIndices")]
fn the_same() {
    joined(&mut [vec![], vec![]], 1, 1);
}

#[test]
#[should_panic(expected = "two that differ: IndexOutOfBounds")]
fn too_far() {
    joined(&mut [vec![], vec![]], 2, 2);
}

#[test]
fn swaps() {
    let mut list = vec![1, 2, 3, 4];
    swapped(&mut list, 0, 2);
    assert_eq!(list, [4, 5, 11, 2]);
}

#[test]
fn with_views() {
    let mut lists = [vec!["a"], vec!["b"]];
    views(&mut lists, 0, 1);
    assert_eq!(lists[0], ["a", "b"]);
}

#[test]
fn with_three() {
    let mut list = [1, 2, 3];
    three(&mut list);
    assert_eq!(list, [3, 2, 3]);
}

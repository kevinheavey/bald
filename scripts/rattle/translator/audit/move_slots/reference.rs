// Two adjacent jobs from the flatten experiment. Scoped threads keep
// scheduler internals out of this comparison.
use std::mem::MaybeUninit;

fn move_part<T>(output: &mut [MaybeUninit<T>], input: Vec<T>) {
    for (slot, value) in output.iter_mut().zip(input) {
        slot.write(value);
    }
}

pub fn flatten<T: Send>(front: Vec<T>, back: Vec<T>, reserve: usize) -> Vec<T> {
    let len = front.len().checked_add(back.len()).unwrap();
    let mut result = Vec::with_capacity(len.max(reserve));
    let prefix = &mut result.spare_capacity_mut()[..len];
    let (left, right) = prefix.split_at_mut(front.len());
    std::thread::scope(|scope| {
        scope.spawn(move || move_part(left, front));
        move_part(right, back);
    });
    // SAFETY: the join completed both writes into a disjoint partition
    // of the prefix. No slots in the spare tail become visible.
    unsafe { result.set_len(len) };
    result
}

//! A pair of `&mut` that an `if` or `match` chooses, in a variable. Passed on whole, it is refused.
#[derive(Debug, Default, PartialEq)]
pub struct Header {
    pub stack: u64,
    pub stack_now: u64,
    pub heap: u64,
    pub heap_now: u64,
    pub names: Vec<String>,
    pub others: Vec<String>,
}

pub fn set(header: &mut Header, stack: bool, reserve: u64, commit: Option<u64>) -> u64 {
    let fields =
        if stack { (&mut header.stack, &mut header.stack_now) } else { (&mut header.heap, &mut header.heap_now) };
    *fields.0 = reserve;
    if let Some(value) = commit {
        *fields.1 += value;
    }
    header.stack + header.heap_now
}

pub fn put(header: &mut Header, kind: u8, name: &str) -> usize {
    let chosen = match kind {
        0 => (&mut header.names, 10),
        1 => (&mut header.others, 20),
        _ => return 0,
    };
    chosen.0.push(name.to_owned());
    chosen.0.len() + chosen.1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pairs() {
        let mut header = Header::default();
        assert_eq!(set(&mut header, true, 5, None), 5);
        assert_eq!(set(&mut header, false, 7, Some(3)), 8);
        assert_eq!(set(&mut header, false, 8, Some(4)), 12);
        assert_eq!((header.stack, header.stack_now, header.heap, header.heap_now), (5, 0, 8, 7));
    }

    #[test]
    fn lists() {
        let mut header = Header::default();
        assert_eq!([put(&mut header, 0, "a"), put(&mut header, 1, "b"), put(&mut header, 1, "c")], [11, 21, 22]);
        assert_eq!(put(&mut header, 2, "d"), 0);
        assert_eq!((header.names.len(), header.others.join(" ")), (1, "b c".to_owned()));
    }
}

fn both(pair: (&mut u64, &mut u64)) {
    *pair.0 += 1;
    *pair.1 += 2;
}

pub fn passed(header: &mut Header, stack: bool) {
    let fields =
        if stack { (&mut header.stack, &mut header.stack_now) } else { (&mut header.heap, &mut header.heap_now) };
    both(fields);
}

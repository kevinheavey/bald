pub struct Chunk {
    pub bytes: Vec<u8>,
    pub relocs: Vec<u32>,
}
pub struct Object {
    pub names: Vec<String>,
    pub data: Vec<Chunk>,
    pub code: Vec<Chunk>,
}

pub fn blank(objects: &[Object], data: &[(usize, usize)]) -> bool {
    data.iter().any(|&(o, d)| {
        let chunk = &objects[o].data[d];
        objects[o].names[d].starts_with(".bss") && chunk.bytes.iter().all(|&b| b == 0)
    })
}

pub fn wanted(objects: &[Object], data: &[(usize, usize)], all: bool) -> bool {
    data.iter().any(|&(o, d)| {
        objects[o].data[d]
            .relocs
            .iter()
            .any(|&kind| if all { matches!(kind, 2 | 5) } else { matches!(kind, 2 | 5) && o > 0 })
    })
}

pub fn merged(objects: &[Object], code: &[(usize, usize)], data: &[(usize, usize)]) -> usize {
    let mut code = code.iter().copied().filter(|&(o, c)| !objects[o].code[c].relocs.is_empty()).peekable();
    let mut data = data.iter().copied().peekable();
    let chunks = std::iter::from_fn(|| {
        let next = code.peek().map(|&(o, _)| o);
        match (next, data.peek()) {
            (Some(c), Some(&(d, _))) if d < c => data.next().map(|(o, d)| (o, &objects[o].data[d])),
            (Some(_), _) => code.next().map(|(o, c)| (o, &objects[o].code[c])),
            (None, _) => data.next().map(|(o, d)| (o, &objects[o].data[d])),
        }
    });
    let mut n = 0;
    for (o, chunk) in chunks {
        n += o + chunk.relocs.len();
    }
    n
}

pub fn peeks(data: &[(usize, usize)]) -> usize {
    let mut data = data.iter().copied().peekable();
    match data.peek() {
        Some(&(d, _)) if d < 5 => d,
        _ => 0,
    }
}

pub fn made(n: usize) -> usize {
    let mut i = 0;
    let mut sum = 0;
    for x in std::iter::from_fn(|| {
        i += 1;
        (i < n).then_some(i)
    }) {
        sum += x;
    }
    sum
}

pub fn step(data: &[(usize, usize)]) -> usize {
    let mut data = data.iter().copied().peekable();
    let mut take = || match data.peek() {
        Some(&(d, _)) if d < 5 => data.next(),
        _ => None,
    };
    take().map_or(0, |(d, _)| d)
}

pub struct Options {
    pub gc: bool,
    pub shared: bool,
}
fn reserves(o: &Options) -> bool {
    !o.gc && !o.shared
}
pub struct Input<'c> {
    pub list: Vec<u32>,
    pub opts: &'c Options,
    pub want: bool,
}
pub fn emits(input: Input<'_>) -> bool {
    let Input { ref list, opts, want } = input;
    want || !list.is_empty() || reserves(opts)
}
pub struct State<'c> {
    pub lists: Vec<Vec<u32>>,
    pub opts: &'c Options,
}
pub struct Outer<'c> {
    pub state: State<'c>,
    pub list: Vec<&'c Object>,
    pub want: bool,
}
pub fn emits_outer(mut input: Outer<'_>) -> usize {
    let Outer { ref list, want, .. } = input;
    let State { ref mut lists, opts } = input.state;
    let e = want || !list.is_empty() || reserves(opts);
    lists.push(vec![]);
    lists.len() + usize::from(e) + list.len()
}

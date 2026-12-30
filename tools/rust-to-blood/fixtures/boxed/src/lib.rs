//! Functions in a `Box`, in an `Option` of a tuple, or behind an `Option<&mut dyn FnMut>`; lists as objects.
pub type Remap = Box<dyn Fn(&str, usize) -> Option<String> + Send + Sync>;

pub struct Args {
    pub size: usize,
    pub remap: Option<Remap>,
}

pub struct Named {
    pub show: Box<dyn Fn(u64) -> String>,
    pub more: u64,
}

pub fn path_of(remap: Option<&(dyn Fn(&str, usize) -> Option<String> + Send + Sync)>, path: &str) -> String {
    remap.and_then(|r| r(path, 7)).unwrap_or(path.to_owned())
}

pub fn paths(args: &Args) -> Vec<String> {
    let mut out = vec![path_of(args.remap.as_deref(), "a")];
    if let Some(remap) = &args.remap {
        out.extend(remap("b", args.size));
    }
    out
}

pub fn shown(named: &Named) -> String {
    (named.show)(named.more)
}

pub fn finish(job: Box<dyn FnOnce(u32) -> u32>, more: u32) -> u32 {
    job(more) + 1
}

pub fn ends(done: Option<Box<dyn FnOnce() -> u64 + '_>>) -> u64 {
    match done {
        Some(done) => done(),
        None => 0,
    }
}

pub fn stepped(values: &[u64], mut told: Option<&mut dyn FnMut(usize, u64) -> bool>) -> usize {
    let mut kept = 0;
    for (i, &v) in values.iter().enumerate() {
        if let Some(told) = &mut told {
            kept += usize::from(told(i, v));
        }
    }
    if let Some(told) = told {
        told(values.len(), 0);
    }
    kept
}

pub fn answered(id: u32, mut set: Option<&mut dyn FnMut(u32) -> Option<u64>>) -> u64 {
    set.as_mut().and_then(|set| set(id)).unwrap_or(9)
}

pub fn run(f: Box<dyn Fn() -> usize>) -> usize {
    f()
}
pub trait Bytes {
    fn part(&self, at: usize, len: usize) -> Option<Vec<u8>>;
    fn size(&self) -> usize;
}
impl Bytes for &[u8] {
    fn part(&self, at: usize, len: usize) -> Option<Vec<u8>> {
        Some(self.get(at..at + len)?.to_vec())
    }
    fn size(&self) -> usize {
        self.len()
    }
}
pub struct Twice(pub Vec<u8>);
impl Bytes for Twice {
    fn part(&self, at: usize, len: usize) -> Option<Vec<u8>> {
        let mut out = self.0.get(at..at + len)?.to_vec();
        out.extend_from_slice(&self.0[at..at + len]);
        Some(out)
    }
    fn size(&self) -> usize {
        self.0.len() * 2
    }
}
pub fn read(from: &dyn Bytes) -> (usize, Option<Vec<u8>>) {
    (from.size(), from.part(1, 2))
}
pub struct Section<'a> {
    pub label: Option<&'a dyn Fn(u32) -> Option<u64>>,
    pub at: u64,
}
pub fn labelled(section: &Section<'_>, n: u32) -> Option<u64> {
    let (label, at) = (section.label?, section.at + 1);
    Some(label(n)? + at)
}
#[derive(Clone, Copy)]
pub enum Read<'a> {
    Symbol(&'a [u8]),
    Output(usize),
}
pub type Fixed<'a> = dyn Fn(Read<'_>) -> bool + 'a;
pub struct Settled(pub Vec<u64>);
pub struct Context<'b> {
    loads: Option<(&'b Settled, &'b Fixed<'b>)>,
    scale: u64,
}
impl Context<'_> {
    fn reads(&self, read: Read<'_>) -> Option<u64> {
        let (loads, fixed) = self.loads?;
        fixed(read).then(|| loads.0.len() as u64 * self.scale)
    }
    fn note(&self, name: &[u8]) -> u64 {
        if let Some((loads, fixed)) = self.loads
            && fixed(Read::Symbol(name))
        {
            loads.0[0]
        } else {
            0
        }
    }
}
pub fn evaluate(loads: Option<(&Settled, &Fixed<'_>)>, scope: Option<u32>, n: usize) -> u64 {
    let loads = loads.filter(|_| scope.is_none());
    let kept = |key: usize| loads.and_then(|(loads, _)| loads.0.get(key));
    if let Some(value) = kept(n) {
        return *value;
    }
    let context = Context { loads, scale: 3 };
    match loads {
        Some((_, fixed)) if fixed(Read::Output(n)) => context.reads(Read::Output(n)).unwrap_or(1) + context.note(b"ab"),
        Some(_) => context.reads(Read::Symbol(b"abc")).unwrap_or(2),
        None => context.reads(Read::Output(n)).unwrap_or(4),
    }
}
pub type SharedBytes = std::sync::Arc<dyn AsRef<[u8]> + Send + Sync>;
pub enum OutputBytes {
    Owned(Vec<u8>),
    Shared(SharedBytes),
}
impl OutputBytes {
    pub fn get(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Shared(bytes) => (**bytes).as_ref(),
        }
    }
}
pub fn stream(bytes: &SharedBytes, out: &mut Vec<OutputBytes>) {
    out.push(OutputBytes::Shared(bytes.clone()));
    out.push(OutputBytes::Owned(bytes.as_ref().as_ref()[1..].to_vec()));
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boxes() {
        let from = String::from("a");
        let remap: Remap = Box::new(move |path, i| (path == from).then(|| format!("{path}{i}")));
        let args = Args { size: 3, remap: Some(remap) };
        assert_eq!(paths(&args), ["a7"]);
        assert_eq!(paths(&Args { size: 3, remap: Some(Box::new(|path, i| Some(format!("{i}{path}")))) }), ["7a", "3b"]);
        assert_eq!(paths(&Args { size: 3, remap: None }), ["a"]);
        assert_eq!(shown(&Named { show: Box::new(|x| format!("<{x}>")), more: 4 }), "<4>");
    }

    #[test]
    fn once() {
        let list = vec![1, 2, 3];
        assert_eq!(finish(Box::new(move |x| x + list.len() as u32), 5), 9);
        assert_eq!(ends(None), 0);
        let mut at = 5;
        assert_eq!(
            ends(Some(Box::new(|| {
                at += 1;
                at
            }))),
            6
        );
        assert_eq!(at, 6);
    }

    #[test]
    fn changing() {
        let mut sum = 0;
        let mut told = |i: usize, v: u64| {
            sum += v * i as u64;
            v > 3
        };
        assert_eq!(stepped(&[3, 4, 5], Some(&mut told)), 2);
        assert_eq!(sum, 14);
        assert_eq!(stepped(&[3, 4, 5], None), 0);
        assert_eq!(answered(3, None), 9);
        assert_eq!(answered(3, Some(&mut |i| Some(u64::from(i) + 1))), 4);
        assert_eq!(answered(3, Some(&mut |_| None)), 9);
    }

    #[test]
    fn boxed() {
        let mut from = String::from("abc");
        let f: Box<dyn Fn() -> usize> = Box::new(move || from.len());
        from = String::new();
        assert_eq!(run(f), 3);
        assert_eq!(from.len(), 0);
    }
    #[test]
    fn plain() {
        let mut from = String::from("abc");
        let f = move || from.len();
        from = String::new();
        assert_eq!(f(), 3);
        assert_eq!(from.len(), 0);
    }
    #[test]
    fn moved_part() {
        let mut pair = (1usize, 2usize);
        let f = move || pair.0 + 1;
        pair.0 = 7;
        assert_eq!((f(), pair.0), (2, 7));
    }
    #[test]
    fn references() {
        let (a, b) = (1usize, 2usize);
        let mut r = &a;
        let f = move || *r + 1;
        assert_eq!(*r, 1);
        r = &b;
        assert_eq!((f(), *r), (2, 2));
    }

    #[test]
    fn lists() {
        let bytes: &[u8] = &[1, 2, 3, 4];
        assert_eq!(read(&bytes), (4, Some(vec![2, 3])));
        assert_eq!(read(&Twice(vec![5, 6, 7])), (6, Some(vec![6, 7, 6, 7])));
        assert_eq!(read(&&bytes[2..]), (2, None));
    }
    #[test]
    fn tried() {
        let label = |n: u32| (n > 2).then_some(u64::from(n) * 10);
        assert_eq!(labelled(&Section { label: Some(&label), at: 4 }, 3), Some(35));
        assert_eq!(labelled(&Section { label: Some(&label), at: 4 }, 2), None);
        assert_eq!(labelled(&Section { label: None, at: 4 }, 3), None);
    }
    #[test]
    fn beside() {
        let settled = Settled(vec![7, 8]);
        let fixed = |read: Read<'_>| match read {
            Read::Symbol(name) => name.len() == 2,
            Read::Output(n) => n == 5,
        };
        assert_eq!(evaluate(Some((&settled, &fixed)), None, 1), 8);
        assert_eq!(evaluate(Some((&settled, &fixed)), None, 5), 6 + 7);
        assert_eq!(evaluate(Some((&settled, &fixed)), None, 6), 2);
        assert_eq!(evaluate(Some((&settled, &fixed)), Some(1), 5), 4);
        assert_eq!(evaluate(None, None, 0), 4);
    }

    #[test]
    fn shared_bytes() {
        let row: Vec<u8> = vec![1, 2, 3];
        let bytes: SharedBytes = std::sync::Arc::new(row.clone());
        let mut out = Vec::new();
        stream(&bytes, &mut out);
        drop(bytes);
        assert_eq!(out[0].get(), row);
        assert_eq!(out[1].get(), &row[1..]);
        assert_eq!(out.iter().map(|o| o.get().len()).sum::<usize>(), 5);
    }
}

mod taken_out {
    struct Kept(Option<Box<Vec<u32>>>, Option<Vec<u32>>);
    impl Kept {
        fn take(&mut self) -> Option<usize> {
            let kept = self.0.take()?;
            let more = self.1.take()?;
            Some(kept.len() + more.len())
        }
        fn out(&mut self) -> Option<Vec<u32>> {
            self.0.take().map(|facts| *facts)
        }
    }
    #[test]
    fn a() {
        let mut kept = Kept(Some(Box::new(vec![1])), Some(vec![2, 3]));
        assert_eq!(kept.take(), Some(3));
        assert_eq!(kept.take(), None);
    }
    #[test]
    fn b() {
        let mut kept = Kept(Some(Box::new(vec![1])), Some(vec![2, 3]));
        assert_eq!(kept.out(), Some(vec![1]));
        assert_eq!(kept.out(), None);
    }
    struct Pair {
        a: Box<Vec<u32>>,
        b: u32,
    }
    fn whole(x: Box<Vec<u32>>) -> Vec<u32> {
        *x
    }
    #[test]
    fn c() {
        let b = Box::new(vec![1u32, 2]);
        let mut v = *b;
        v.push(3);
        assert_eq!(v, [1, 2, 3]);
        assert_eq!(whole(Box::new(v)), [1, 2, 3]);
        let p = Pair { a: Box::new(vec![4]), b: 5 };
        let a = *p.a;
        assert_eq!((a, p.b), (vec![4], 5));
    }
}

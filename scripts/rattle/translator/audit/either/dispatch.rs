// Exercise all the optimized iterator overrides through trait bounds,
// including the remaining iterator after each short-circuiting operation.
use either::{Either, Left, Right};
use std::fmt::{self, Write};
use std::iter::Iterator as Walk;
use std::pin::Pin;

fn trace<T, I, F>(input: I, value: F)
where
    I: Walk<Item = T> + DoubleEndedIterator + Clone,
    T: Copy,
    F: Fn(T) -> usize + Copy,
{
    let mix = |s: usize, v: T| (s * 31 + value(v)) % 100003;
    let front = Walk::fold(input.clone(), 1, mix);
    let back = <I as DoubleEndedIterator>::rfold(input.clone(), 1, mix);
    let mut walk = 1usize;
    input.clone().for_each(|v| walk = mix(walk, v));
    assert_eq!(walk, front);
    let all: Vec<_> = input.clone().collect();
    let (evens, odds): (Vec<_>, Vec<_>) = input.clone().partition(|v| value(*v) % 2 == 0);
    let sum = |s: &[T]| s.iter().fold(1usize, |a, v| mix(a, *v));
    assert_eq!(sum(&all), front);
    println!("{} {} {} {}", front, back, sum(&evens), sum(&odds));

    for threshold in [0usize, 4, 100] {
        let mut a = input.clone();
        let mut b = input.clone();
        let mut c = input.clone();
        let mut d = input.clone();
        let mut e = input.clone();
        let mut f = input.clone();
        let flag = a.all(|v| value(v) < threshold);
        let any = b.any(|v| value(v) >= threshold);
        let found = c.find(|v| value(*v) >= threshold);
        let mapped = d.find_map(|v| if value(v) >= threshold { Some(value(v)) } else { None });
        let pos = e.position(|v| value(v) >= threshold);
        let last = f.rfind(|v| value(*v) < threshold);
        assert_ne!(flag, any);
        assert_eq!(found.map(value), mapped);
        let next = a.next().map(value);
        assert_eq!(next, b.next().map(value));
        assert_eq!(next, c.next().map(value));
        assert_eq!(next, d.next().map(value));
        assert_eq!(next, e.next().map(value));
        println!("{} {:?} {:?} {:?} {:?} {:?}", flag, mapped, pos, next, last.map(value), f.next_back().map(value));
    }
}

struct Fails;
impl fmt::Display for Fails {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("partial")?;
        Err(fmt::Error)
    }
}
fn replace<T: Clone>(a: &mut T, b: &T) {
    Clone::clone_from(a, b);
}
fn write<W: Write>(w: &mut W) {
    assert!(w.write_fmt(format_args!("a{}b", Fails)).is_err());
}

fn main() {
    for left in [true, false] {
        for n in [0usize, 1, 5, 23] {
            let it: Either<_, _> = if left { Left(0usize..n) } else { Right((0usize..n).rev()) };
            trace(it.clone(), |v| v);
            let mixed: Either<_, _> = if left { Left(0usize..n) } else { Right(0u32..n as u32) };
            trace(mixed.factor_into_iter(), |v| match v {
                Left(l) => l,
                Right(r) => r as usize + 1,
            });
            let nested: Either<_, _> = if n == 5 { Left(it) } else { Right(it) };
            trace(nested, |v| v);
        }

        let mut v: Either<Vec<usize>, Vec<usize>> = if left { Left(vec![1, 2, 3]) } else { Right(vec![4, 5, 6, 7]) };
        let initial = v.iter().fold(0usize, |s, n| s + *n);
        v.iter_mut().for_each(|n| *n += 1);
        let after = v.factor_iter().fold(0usize, |s, n| {
            s + match n {
                Left(i) => *i,
                Right(i) => *i,
            }
        });
        v.factor_iter_mut().for_each(|n| match n {
            Left(i) => *i += 2,
            Right(i) => *i += 3,
        });
        let mut pinned = Pin::new(&mut v);
        let len = match pinned.as_ref().as_pin_ref() {
            Left(l) => l.len(),
            Right(r) => r.len(),
        };
        match pinned.as_mut().as_pin_mut() {
            Left(mut l) => l.push(20),
            Right(mut r) => r.push(30),
        };
        assert_eq!(after, initial + len);
        println!("{} {} {:?}", initial, after, v);

        let mut a: Either<String, String> =
            if left { Left(String::with_capacity(64)) } else { Right(String::with_capacity(64)) };
        let b = if left { Left(String::from("L")) } else { Right(String::from("R")) };
        replace(&mut a, &b);
        write(&mut a);
        println!("{:?}", a);
    }
}

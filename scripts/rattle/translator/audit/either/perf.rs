// Run every workload in compare. Extra arguments isolate timings for
// each case in the exact same binaries.
use either::{Either, Left, Right};
use std::fmt::Write;
use std::hint::black_box;

fn digest<I: Iterator<Item = usize>>(it: I, seed: usize) -> usize {
    it.fold(seed, |s, i| s.wrapping_mul(33).wrapping_add(i))
}
fn main() {
    let which = std::env::args().count() - 1;
    if which == 0 || which == 1 {
        let mut s = 1usize;
        for i in 0..180000usize {
            let it = 0..black_box(1024usize);
            s = if black_box(i % 2 == 0) { digest(it, s) } else { digest(it.rev(), s) };
        }
        println!("range {}", s);
    }
    if which == 0 || which == 2 {
        let mut s = 1usize;
        for i in 0..180000usize {
            let it = 0..black_box(1024usize);
            let pair: Either<_, _> = if black_box(i % 2 == 0) { Left(it) } else { Right(it.rev()) };
            s = digest(pair, s);
        }
        println!("forwarded {}", s);
    }
    if which == 0 || which == 3 {
        let mut s = 0usize;
        for i in 0..400000usize {
            let it = 0..black_box(1024usize);
            let mut pair: Either<_, _> = if black_box(i % 2 == 0) { Left(it) } else { Right(it.rev()) };
            let goal = black_box(i % 1024);
            s += pair.position(|v| (v * 313) % 1024 == goal).unwrap();
        }
        println!("position {}", s);
    }
    if which == 0 || which == 4 {
        let mut dst: Either<String, String> = Left(String::with_capacity(256));
        let source = Left(String::from("repeated text replacement in a preallocated buffer"));
        for _ in 0..10000000usize {
            black_box(&mut dst).clone_from(black_box(&source));
        }
        match dst {
            Left(v) => println!("clone {} {}", v, v.capacity()),
            Right(_) => panic!(),
        }
    }
    if which == 0 || which == 5 {
        let mut out: Either<String, String> = Right(String::with_capacity(256));
        let mut s = 0usize;
        for i in 0..1000000usize {
            out.write_fmt(format_args!("file{}:{}", i, i % 997)).unwrap();
            let v = match &mut out {
                Left(v) => v,
                Right(v) => v,
            };
            s += black_box(v.len());
            v.clear();
        }
        println!("format {}", s);
    }
}

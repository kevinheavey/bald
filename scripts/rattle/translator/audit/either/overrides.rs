use either::{Either, Left, Right};
use std::fmt::Write;

fn main() {
    for left in [true, false] {
        for count in [0usize, 1, 3, 17, 255] {
            let range = 0usize..count;
            let iter: Either<_, _> = if left { Left(range) } else { Right(range.rev()) };
            let a = iter.clone().fold(7usize, |x, i| (x * 31 + i) % 1000003);
            let b = iter.rfold(7usize, |x, i| (x * 31 + i) % 1000003);
            let source: Either<_, _> = if left { Left(0usize..count) } else { Right(0u32..count as u32) };
            let a2 = source.clone().factor_into_iter().fold(7usize, |x, i| {
                let y = match i {
                    Left(l) => l,
                    Right(r) => r as usize + 1,
                };
                (x * 31 + y) % 1000003
            });
            let b2 = source.factor_into_iter().rfold(7usize, |x, i| {
                let y = match i {
                    Left(l) => l,
                    Right(r) => r as usize + 1,
                };
                (x * 31 + y) % 1000003
            });
            println!("{} {} {} {}", a, b, a2, b2);
        }
        for same in [true, false] {
            for payload in ["", "λж", "a longer replacement than the original destination"] {
                let mut buffer = String::with_capacity(128);
                buffer.push_str("destination buffer");
                let old = buffer.as_ptr();
                let mut target: Either<String, String> = if left { Left(buffer) } else { Right(buffer) };
                let source: Either<String, String> =
                    if left == same { Left(String::from(payload)) } else { Right(String::from(payload)) };
                target.clone_from(&source);
                let text = match &target {
                    Left(t) => t,
                    Right(t) => t,
                };
                if same {
                    assert_eq!(old, text.as_ptr());
                    assert!(text.capacity() >= 128);
                }
                target.write_fmt(format_args!("-{}-{}", 17, "é")).unwrap();
                match target {
                    Left(t) => println!("L {}", t),
                    Right(t) => println!("R {}", t),
                }
            }
        }
    }
}

use either::{Either, Left, Right};

fn mutate<T: AsMut<str>>(s: &mut T, upper: bool) {
    if upper {
        s.as_mut().make_ascii_uppercase();
    } else {
        s.as_mut().make_ascii_lowercase();
    }
}
fn text<T: AsRef<str>>(s: &T) -> &str {
    s.as_ref()
}
fn main() {
    for initial in ["", "simple", "aßΩZ", "東京Mix", "a\0b", "🚀Az"] {
        for left in [true, false] {
            let mut borrowed = String::from(initial);
            let mut value: Either<String, &mut String> =
                if left { Left(String::from(initial)) } else { Right(&mut borrowed) };
            let start = text(&value).as_ptr();
            for upper in [true, false, true] {
                mutate(&mut value, upper);
                let view = text(&value);
                assert_eq!(view.as_ptr(), start);
                println!("{:?}", view);
            }
            // Ordinary method syntax should still select the inherent
            // methods used by Rayon, even with the generic trait in scope.
            assert_eq!(value.as_ref().either(|_| true, |_| false), left);
            value.as_mut().either(|s| s.push('!'), |s| s.push('!'));
            println!("{:?}", text(&value));
            drop(value);
            println!("{:?}", borrowed);
        }
    }
}

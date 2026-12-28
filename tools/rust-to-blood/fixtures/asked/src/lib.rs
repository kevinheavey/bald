//! `?` on an `Option<&mut T>`, as it is and with an error.

use anyhow::Context;

macro_rules! say { ($o:expr, $($t:tt)*) => { $o.push_str(&format!($($t)*)) } }

#[test]
fn idx() {
    let mut out = String::new();
    fn f(v: &mut [u32], i: usize) -> Result<u32, String> {
        let s = v.get_mut(i).ok_or("no")?;
        *s += 5;
        let o = *s;
        *v.first_mut().ok_or_else(|| format!("none {i}"))? += 1;
        Ok(o)
    }
    let mut v = vec![1u32, 2];
    let r = [f(&mut v, 1), f(&mut v, 0), f(&mut v, 2)];
    let e = f(&mut [], 0);
    say!(out, "{r:?} {e:?} {v:?}");
    assert_eq!(out, "[Ok(7), Ok(7), Err(\"no\")] Err(\"no\") [8, 7]");
}
#[test]
fn opt() {
    let mut out = String::new();
    struct M {
        o: Option<Vec<u32>>,
        k: u32,
    }
    fn f(m: &mut M) -> Result<usize, String> {
        let v = m.o.as_mut().ok_or("empty")?;
        v.push(m.k);
        let n = v.len();
        if n > 3 {
            return Err(format!("long {n}"));
        }
        m.k += 1;
        Ok(n)
    }
    let mut m = M { o: None, k: 1 };
    let a = f(&mut m);
    m.o = Some(vec![7]);
    let r = [a, f(&mut m), f(&mut m), f(&mut m)];
    say!(out, "{r:?} {:?} {}", m.o, m.k);
    assert_eq!(out, "[Err(\"empty\"), Ok(2), Ok(3), Err(\"long 4\")] Some([7, 1, 2, 3]) 3");
}
#[test]
fn opt_list() {
    let mut out = String::new();
    fn f(v: &mut Vec<Option<Vec<u32>>>, i: usize) -> Result<(), u32> {
        v[i].as_mut().ok_or_else(|| i as u32)?.push(9);
        Ok(())
    }
    let mut v = vec![None, Some(vec![1])];
    let r = [f(&mut v, 0), f(&mut v, 1)];
    say!(out, "{r:?} {v:?}");
    assert_eq!(out, "[Err(0), Ok(())] [None, Some([1, 9])]");
}
#[test]
fn enumd() {
    let mut out = String::new();
    enum E {
        A(Vec<u32>),
        B,
    }
    impl E {
        fn at(&mut self, i: usize) -> Option<&mut u32> {
            match self {
                E::A(v) => v.get_mut(i),
                _ => None,
            }
        }
    }
    fn f(e: &mut E, i: usize) -> Result<u32, String> {
        let x = e.at(i).ok_or_else(|| format!("at {i}"))?;
        *x *= 3;
        Ok(*x)
    }
    let mut e = E::A(vec![1, 2]);
    let r = [f(&mut e, 1), f(&mut e, 1), f(&mut e, 2), f(&mut E::B, 0)];
    if let E::A(v) = e {
        say!(out, "{r:?} {v:?}");
    }
    assert_eq!(out, "[Ok(6), Ok(18), Err(\"at 2\"), Err(\"at 0\")] [1, 18]");
}
#[test]
fn eager() {
    let mut out = String::new();
    fn f(v: &mut [u32], n: &mut u32, i: usize) -> Result<(), u32> {
        let mut c = || {
            *n += 1;
            *n
        };
        *v.get_mut(i).ok_or(c())? += 1;
        Ok(())
    }
    let mut v = vec![1u32, 2];
    let mut n = 0;
    let r = [f(&mut v, &mut n, 0), f(&mut v, &mut n, 5), f(&mut v, &mut n, 1)];
    say!(out, "{r:?} {n} {v:?}");
    assert_eq!(out, "[Ok(()), Err(2), Ok(())] 3 [2, 3]");
}
#[test]
fn convert() {
    let mut out = String::new();
    #[derive(Debug)]
    struct X(String);
    impl From<&str> for X {
        fn from(s: &str) -> X {
            X(format!("<{s}>"))
        }
    }
    fn f(v: &mut [u32], i: usize) -> Result<u32, X> {
        let s = v.get_mut(i).ok_or("gone")?;
        *s = 0;
        Ok(1)
    }
    let mut v = vec![1u32, 2];
    let r = f(&mut v, 1).unwrap();
    say!(out, "{r} {} {v:?}", f(&mut v, 2).unwrap_err().0);
    assert_eq!(out, "1 <gone> [1, 0]");
}
#[test]
fn plain() {
    let mut out = String::new();
    fn f(v: &mut Vec<u32>, i: usize) -> Option<u32> {
        let s = v.get_mut(i)?;
        *s += 1;
        *v.last_mut()? += 10;
        v.iter().copied().max()
    }
    let mut v = vec![1u32, 2];
    let r = [f(&mut v, 0), f(&mut v, 7)];
    say!(out, "{r:?} {v:?}");
    assert_eq!(out, "[Some(12), None] [2, 12]");
}
#[test]
fn split() {
    let mut out = String::new();
    fn f(b: &mut [u8], n: usize) -> Result<usize, String> {
        let mut r = &mut b[..];
        r.split_off_mut(..n).ok_or("short")?.fill(1);
        *r.split_off_first_mut().ok_or("end")? = 2;
        Ok(r.len())
    }
    let mut b = [0u8; 3];
    let r = [f(&mut b, 1), f(&mut b, 3), f(&mut b, 4)];
    say!(out, "{r:?} {b:?}");
    assert_eq!(out, "[Ok(1), Err(\"end\"), Err(\"short\")] [1, 1, 1]");
}
#[test]
fn context() {
    let mut out = String::new();
    fn f(v: &mut [u32], i: usize) -> anyhow::Result<u32> {
        let s = v.get_mut(i).context("out of range")?;
        anyhow::ensure!(*s != 0, "zero");
        *s -= 1;
        let w = v.first_mut().with_context(|| format!("no first {i}"))?;
        *w += 2;
        Ok(*w)
    }
    let mut v = vec![1u32, 2];
    let mut o = vec![];
    for i in [0, 1, 1, 1, 4] {
        o.push(match f(&mut v, i) {
            Ok(n) => format!("{n}"),
            Err(e) => format!("{e:#}"),
        });
    }
    say!(out, "{o:?} {v:?}");
    assert_eq!(out, "[\"2\", \"4\", \"6\", \"zero\", \"out of range\"] [6, 0]");
}
#[test]
fn context_opt() {
    let mut out = String::new();
    struct M {
        o: Option<Vec<u32>>,
    }
    fn f(m: &mut M) -> anyhow::Result<usize> {
        let v = m.o.as_mut().context("nothing")?;
        v.push(1);
        Ok(v.len())
    }
    let mut m = M { o: None };
    let e = f(&mut m).unwrap_err().to_string();
    m.o = Some(vec![]);
    let n = f(&mut m).unwrap() + f(&mut m).unwrap();
    say!(out, "{e} {n} {:?}", m.o);
    assert_eq!(out, "nothing 3 Some([1, 1])");
}
#[test]
fn opt_plain() {
    let mut out = String::new();
    struct M {
        o: Option<Vec<u32>>,
    }
    fn f(m: &mut M) -> Option<usize> {
        let v = m.o.as_mut()?;
        v.push(1);
        Some(v.len())
    }
    let mut m = M { o: None };
    let a = f(&mut m);
    m.o = Some(vec![]);
    say!(out, "{a:?} {:?} {:?} {:?}", f(&mut m), f(&mut m), m.o);
    assert_eq!(out, "None Some(1) Some(2) Some([1, 1])");
}
#[test]
fn context_enum() {
    let mut out = String::new();
    enum E {
        A(Vec<u32>),
        B,
    }
    impl E {
        fn at(&mut self, i: usize) -> Option<&mut u32> {
            match self {
                E::A(v) => v.get_mut(i),
                _ => None,
            }
        }
    }
    fn f(e: &mut E, i: usize) -> anyhow::Result<()> {
        let x = e.at(i).context("no item")?;
        *x *= 3;
        Ok(())
    }
    let mut e = E::A(vec![1, 2]);
    let r = [f(&mut e, 1).is_ok(), f(&mut e, 2).is_ok()];
    let w = f(&mut E::B, 0).unwrap_err().to_string();
    if let E::A(v) = e {
        say!(out, "{r:?} {w} {v:?}");
    }
    assert_eq!(out, "[true, false] no item [1, 6]");
}
#[test]
fn loop_() {
    let mut out = String::new();
    fn f(v: &mut [Vec<u32>], k: &[usize]) -> Result<u32, String> {
        let mut n = 0;
        for &i in k {
            let s = v.get_mut(i).ok_or_else(|| format!("no {i} after {n}"))?;
            if s.is_empty() {
                continue;
            }
            n += s.pop().unwrap();
            s.insert(0, n);
        }
        Ok(n)
    }
    let mut v = vec![vec![1, 2], vec![], vec![5]];
    let r = [f(&mut v, &[0, 1, 2]), f(&mut v, &[2, 3]), f(&mut v, &[0, 0])];
    say!(out, "{r:?} {v:?}");
    assert_eq!(out, "[Ok(7), Err(\"no 3 after 7\"), Ok(3)] [[3, 1], [], [7]]");
}

//! Clones with a `Clone` in them that is written by hand.
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::OnceLock;

#[derive(Debug, Default)]
pub struct Class {
    pub inputs: Vec<String>,
    used: Cell<u32>,
}
impl Clone for Class {
    fn clone(&self) -> Self {
        self.used.set(self.used.get() + 1);
        Class { inputs: self.inputs.clone(), used: Cell::new(0) }
    }
}
/// Counts how often it was cloned.
#[derive(Debug, PartialEq)]
pub struct Made(pub u32, pub String);
impl Clone for Made {
    fn clone(&self) -> Self {
        Made(self.0 + 1, self.1.clone())
    }
}
#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    None,
    One(Made),
    Named { made: Made, count: u32 },
}
/// What Blood would copy out of the enum.
#[derive(Clone)]
pub enum Held {
    None,
    One(Class),
}
pub fn held(x: &Held) -> Held {
    x.clone()
}
#[derive(Clone)]
pub struct Whole {
    pub name: String,
    pub parts: Vec<Part>,
    pub pair: (u8, Option<Made>),
    pub known: HashMap<String, Class>,
}
pub fn copies(whole: &Whole) -> (Whole, Whole) {
    (whole.clone(), whole.clone())
}
pub fn given(known: Option<&HashMap<String, Class>>) -> HashMap<String, Class> {
    known.cloned().unwrap_or_default()
}

/// Cells that are filled once, and boxes.
#[derive(Clone, Debug, Default)]
pub struct Late {
    pub names: OnceLock<Vec<String>>,
    pub size: OnceLock<u32>,
    pub class: Option<Box<HashMap<String, Class>>>,
    pub made: Box<Vec<u32>>,
    pub next: Option<Box<Late>>,
}
pub fn late(x: &Late) -> Late {
    x.clone()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn class(n: &str) -> Class {
        Class { inputs: vec![n.to_owned()], used: Cell::new(0) }
    }
    fn made(n: &str) -> Made {
        Made(0, n.to_owned())
    }
    #[test]
    fn counted() {
        let whole = Whole {
            name: "w".into(),
            parts: vec![Part::None, Part::One(made("a")), Part::Named { made: made("b"), count: 3 }],
            pair: (1, Some(made("c"))),
            known: HashMap::from([("k".to_owned(), class("d"))]),
        };
        let (one, mut two) = copies(&whole);
        assert_eq!(whole.known["k"].used.get(), 2);
        assert_eq!(whole.parts[1], Part::One(made("a")));
        assert_eq!(one.parts[1], Part::One(Made(1, "a".into())));
        assert_eq!(one.parts[2], Part::Named { made: Made(1, "b".into()), count: 3 });
        assert_eq!(one.pair, (1, Some(Made(1, "c".into()))));
        two.parts.clear();
        two.known.clear();
        assert_eq!((one.parts.len(), one.known.len(), two.name.as_str()), (3, 1, "w"));
        assert_eq!((one.known["k"].inputs.len(), one.known["k"].used.get()), (1, 0));
    }
    #[test]
    fn out_of_an_enum() {
        assert!(matches!(held(&Held::None), Held::None));
        assert!(matches!(held(&Held::One(class("a"))), Held::One(_)));
    }
    #[test]
    fn lent() {
        let known = HashMap::from([("k".to_owned(), class("d"))]);
        assert_eq!(given(Some(&known))["k"].inputs, ["d"]);
        assert_eq!(known["k"].used.get(), 1);
        assert!(given(None).is_empty());
    }
    #[test]
    fn filled() {
        let mut one = Late::default();
        one.made.push(4);
        let empty = late(&one);
        one.names.set(vec!["n".to_owned()]).unwrap();
        one.size.set(7).unwrap();
        one.class = Some(Box::new(HashMap::from([("k".to_owned(), class("d"))])));
        let two = late(&one);
        assert_eq!((two.names.get().map(|n| n.len()), two.size.get()), (Some(1), Some(&7)));
        assert_eq!((empty.names.get(), empty.size.get(), empty.made.len()), (None, None, 1));
        assert_eq!(two.class.as_ref().map(|c| c.len()), Some(1));
        empty.names.set(Vec::new()).unwrap();
        assert_eq!(one.names.get().unwrap(), &["n"]);
    }
    #[test]
    fn shown() {
        let part = Box::new(Part::One(made("a")));
        assert_eq!(format!("{part:?} {:?}", Some(&part)), "One(Made(0, \"a\")) Some(One(Made(0, \"a\")))");
        assert_eq!(format!("{part:#?}"), "One(\n    Made(\n        0,\n        \"a\",\n    ),\n)");
    }
}

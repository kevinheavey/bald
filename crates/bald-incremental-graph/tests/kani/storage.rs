// Use an inline buffer for the bounded collections, including both LIFO
// work lists. Each dirty walk has at most one seed and five old
// and new edges. Propagation follows at most three current edges.
// Every push checks capacity. Rows contain zero or one target.
#[derive(Clone, Copy, Default)]
struct Vec<T> {
    data: [T; 6],
    used: usize,
}
impl<T: Default> Vec<T> {
    fn new() -> Self {
        Self::default()
    }
}
impl<T: Copy> Vec<T> {
    fn push(&mut self, element: T) {
        self.data[self.used] = element;
        self.used += 1;
    }
    fn pop(&mut self) -> Option<T> {
        self.used = self.used.checked_sub(1)?;
        Some(self.data[self.used])
    }
}
impl Vec<Id> {
    fn sort_unstable(&mut self) {
        assert!(self.used <= 1);
    }
    fn dedup(&mut self) {
        assert!(self.used <= 1);
    }
}
impl PartialEq for Vec<Id> {
    fn eq(&self, other: &Self) -> bool {
        self[..] == other[..]
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.data[..self.used]
    }
}
impl<T> std::ops::DerefMut for Vec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.data[..self.used]
    }
}
// The only iterated vectors are four-node outputs or adjacency rows.
// Check those shapes and expose them directly to symbolic execution.
macro_rules! adjacency {
    ($id:ty) => {
        impl Vec<$id> {
            fn iter(&self) -> std::option::IntoIter<&$id> {
                assert!(self.used <= 1);
                self.first().into_iter()
            }
        }
        impl<'a> IntoIterator for &'a Vec<$id> {
            type Item = &'a $id;
            type IntoIter = std::option::IntoIter<&'a $id>;
            fn into_iter(self) -> Self::IntoIter {
                self.iter()
            }
        }
    };
}
adjacency!(Id);
adjacency!(usize);
impl Vec<Node> {
    fn iter(&self) -> std::slice::Iter<'_, Node> {
        assert!(self.used == 4);
        self.data[..4].iter()
    }
    fn iter_mut(&mut self) -> std::slice::IterMut<'_, Node> {
        assert!(self.used == 4);
        self.data[..4].iter_mut()
    }
}
impl<'a> IntoIterator for &'a Vec<Node> {
    type Item = &'a Node;
    type IntoIter = std::slice::Iter<'a, Node>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'a> IntoIterator for &'a mut Vec<Node> {
    type Item = &'a mut Node;
    type IntoIter = std::slice::IterMut<'a, Node>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}
impl<T: Copy> Extend<T> for Vec<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        for item in items {
            self.push(item);
        }
    }
}
impl<'a, T: Copy> Extend<&'a T> for Vec<T> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, items: I) {
        self.extend(items.into_iter().copied());
    }
}
impl<T: Default + Copy> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut out = Self::new();
        out.extend(items);
        out
    }
}

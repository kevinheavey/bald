pub trait Weight {
    fn weight(&self) -> usize;
}
impl Weight for str {
    fn weight(&self) -> usize {
        self.len() + 1
    }
}
impl<T: Weight + ?Sized> Weight for &T {
    fn weight(&self) -> usize {
        (**self).weight()
    }
}
pub trait Record {
    fn consume<K: Weight + ?Sized>(&mut self, name: &K) -> usize;
    fn pair<K: Weight + ?Sized>(&mut self, name: &K, count: &usize) -> usize {
        self.consume(name) + *count
    }
}
pub trait Field {
    fn field(&mut self, name: &str, count: &usize) -> usize;
}

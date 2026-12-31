use measure::{Field, Record, Weight};
pub struct Total(pub usize);
impl Record for Total {
    fn consume<K: Weight + ?Sized>(&mut self, name: &K) -> usize {
        let amount = name.weight();
        self.0 += amount;
        self.0
    }
}
impl Field for Total {
    fn field(&mut self, name: &str, count: &usize) -> usize {
        Record::pair(self, name, count)
    }
}
pub fn add(total: &mut Total, name: &str, count: usize) -> usize {
    total.field(name, &count)
}

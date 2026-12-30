//! The objects and archive members of a link in turn, read in batches.
#![forbid(unsafe_code)]

/// Reads what waits.
pub trait Parse<E, L, O, M> {
    type Error;
    /// Append the object of each of `eager` to `objects` and the member of each of `lazy` to `members`, in their
    /// order, and leave the first two empty.
    fn parse(
        &mut self,
        eager: &mut Vec<E>,
        lazy: &mut Vec<L>,
        objects: &mut Vec<O>,
        members: &mut Vec<M>,
    ) -> Result<(), Self::Error>;
}

/// Consecutive inputs are read together. What waits in `lazy` follows all of
/// `eager` in the command, so an object that follows a waiting member ends the batch.
pub struct Queue<E, L, O, M> {
    eager: Vec<E>,
    lazy: Vec<L>,
    objects: Vec<O>,
    members: Vec<M>,
    /// For each member, how many objects precede it.
    positions: Vec<usize>,
}

impl<E, L, O, M> Queue<E, L, O, M> {
    #[expect(clippy::new_without_default, reason = "the queue of a link starts here only")]
    pub fn new() -> Self {
        Queue { eager: Vec::new(), lazy: Vec::new(), objects: Vec::new(), members: Vec::new(), positions: Vec::new() }
    }

    /// The next input is an object that the link takes.
    pub fn object<P: Parse<E, L, O, M>>(&mut self, input: E, parser: &mut P) -> Result<(), P::Error> {
        if !self.lazy.is_empty() {
            self.flush(parser)?;
        }
        self.eager.push(input);
        Ok(())
    }

    /// The next inputs are members that something may need.
    pub fn archive(&mut self, mut members: Vec<L>) {
        self.lazy.append(&mut members);
    }

    /// The next input is such a member, which the caller has read.
    pub fn member<P: Parse<E, L, O, M>>(&mut self, member: M, parser: &mut P) -> Result<(), P::Error> {
        self.flush(parser)?;
        self.members.push(member);
        self.positions.push(self.objects.len());
        Ok(())
    }

    /// Read what waits.
    pub fn flush<P: Parse<E, L, O, M>>(&mut self, parser: &mut P) -> Result<(), P::Error> {
        if !self.eager.is_empty() || !self.lazy.is_empty() {
            parser.parse(&mut self.eager, &mut self.lazy, &mut self.objects, &mut self.members)?;
            self.positions.resize(self.members.len(), self.objects.len());
        }
        Ok(())
    }

    pub fn waiting(&self) -> &[E] {
        &self.eager
    }

    /// How many objects and members there are, once nothing waits.
    pub fn counts(&self) -> (usize, usize) {
        (self.objects.len(), self.members.len())
    }

    /// The objects, the members, and for each member how many objects precede it. Nothing may wait.
    pub fn finish(self) -> (Vec<O>, Vec<M>, Vec<usize>) {
        (self.objects, self.members, self.positions)
    }
}

#[test]
fn members_count_the_objects_before_them() {
    struct Same;
    impl Parse<u8, u8, u8, u8> for Same {
        type Error = ();
        fn parse(
            &mut self,
            eager: &mut Vec<u8>,
            lazy: &mut Vec<u8>,
            objects: &mut Vec<u8>,
            members: &mut Vec<u8>,
        ) -> Result<(), ()> {
            objects.append(eager);
            members.append(lazy);
            Ok(())
        }
    }
    let mut queue = Queue::new();
    queue.archive(vec![10]);
    queue.object(0, &mut Same).unwrap();
    queue.object(1, &mut Same).unwrap();
    queue.archive(vec![11, 12]);
    queue.object(2, &mut Same).unwrap();
    assert_eq!(queue.waiting(), [2]);
    queue.member(13, &mut Same).unwrap();
    assert_eq!(queue.counts(), (3, 4));
    queue.archive(vec![14]);
    queue.flush(&mut Same).unwrap();
    assert_eq!(queue.finish(), (vec![0, 1, 2], vec![10, 11, 12, 13, 14], vec![0, 2, 2, 3, 3]));
}

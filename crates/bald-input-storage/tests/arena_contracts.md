Safe APIs cannot retain a non-Send destructor for cross-thread teardown:
```compile_fail,E0277
let storage = bald_input_storage::LinkStorage::new();
storage.retain(std::rc::Rc::new(()));
```

A worker-local arena capability cannot move to another thread:
```compile_fail,E0277
let storage = bald_input_storage::LinkStorage::new();
std::thread::scope(|scope| storage.with_arena(|arena| {
    scope.spawn(move || { arena.alloc(8); });
}));
```

An outstanding mutable slice cannot be duplicated using safe borrowing:
```compile_fail,E0499
let storage = bald_input_storage::LinkStorage::new();
storage.with_arena(|arena| {
    let bytes = arena.alloc(8);
    let first = &mut bytes[..];
    let second = &mut bytes[..];
    first[0] = second[0];
});
```

Borrowed metadata requires an explicit lifetime/destructor proof:
```compile_fail,E0133
let storage = bald_input_storage::LinkStorage::new();
let value = String::from("borrowed");
storage.with_arena(|arena| { arena.boxed_borrowed(&value); });
```

Growth requires exclusive access to the whole buffer:
```compile_fail,E0499
bald_input_storage::LinkStorage::new().with_arena(|arena| {
    let mut buffer = arena.image(16);
    let tail = &mut buffer.bytes()[9..];
    let grown = buffer.grow(32);
    tail[0] = 1;
    let _ = grown;
});
```

Finishing a prefix consumes the complete allocation:
```compile_fail,E0505
bald_input_storage::LinkStorage::new().with_arena(|arena| {
    let mut buffer = arena.image(16);
    let tail = &mut buffer.bytes()[9..];
    let kept = buffer.finish(1);
    tail[0] = 1;
    let _ = kept;
});
```

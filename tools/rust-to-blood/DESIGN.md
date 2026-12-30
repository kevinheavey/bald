# Rust to Blood translator: design

Translates Bald's crates to [Blood](https://github.com/anomalyco/blood). It is an
independent implementation under Bald's MIT licence: no other Rust to Blood
translator, its documentation or its output was consulted.

This records decisions and their reasons. What the translator supports is what it
accepts, and whether it is right is for `check.py`, `mutants.py` and `fixtures.py`
to say.

Sources: **B** Blood's repository, `blood guide` and installed files; **R** rustc
1.100.0's sources, documentation and output; **P** a probe program run with Blood
0.0.25; **C** Bald; **A** asked for by Bald's author; **T** the task's brief.

## Principles

- A Rust standard function becomes Blood's equivalent, and Bald's own code is
  translated line by line. Nothing is replaced to make it faster. [A]
- Bald's source is not changed for the translator. [A]
- What the translator doesn't know is refused, with its file and line. [T]

## Versions

- **Blood 0.0.25.** 0.0.24 wrongly refuses some programs with `view_escapes`. [B]
- **rustc 1.100.0**, which Bald pins, with `RUSTC_BOOTSTRAP=1` in this directory
  only. The front end and the reference build are then the same compiler. [R, C]

## Decisions

| Decision | Why | Sources |
|---|---|---|
| Translate THIR | Types, adjustments, overloaded operators and evaluation order are explicit, while `if`, `match`, loops and names survive | R |
| A crate is compiled together with the Bald crates it depends on, each as a module | rustc gives bodies only for the crate it compiles, and generic functions need their caller's types | R, P |
| Of a dependency, only what is used is translated | The rest is that crate's own work | T |
| Translate each function once for each set of type arguments | Blood has no const generics or associated types | B, P |
| A function that takes or returns an iterator or closure, or returns `&mut`, is written out where it is called | Blood has no type for these | P |
| So is a function that gives an iterator inside a `Result`, an `Option` or a tuple. Its early `None` or error goes to the `?`, `else`, arm or method that looks at the result, once for each place it can come from. Keeping such a result in a variable and an early `return Ok(iterator)` are refused | The iterator's state has to stay in the caller's variables | P |
| So is one that returns a view of a constant, or of text made from bytes | Blood lets no such view leave a function | P |
| `@overflow(wrap)` on each function | Bald's release profile has no overflow checks | B, C, P |
| A shared reference to a small `Copy` value is the value | Only its address differs | R |
| Other shared references are views; `&mut` is a `mut` parameter or a name for a place | Blood has no `mut` reference values | B, P |
| A pattern that binds `&mut` into an enum moves the value out and puts it back on every exit | Blood's `match` cannot change its scrutinee | B, P |
| A `&mut` that a `match` or `if` chooses is a number. A `Copy` value is in a variable and goes back on every exit; another one is swapped into the first place and back | Blood cannot move out of a place that is known only when it runs | P |
| An `Option<&mut T>` from a function is whether there is one, and the indices that lead to it | They can leave the function's code, where a reference cannot | P |
| `take_if(f).map(g)` on a value that holds a reference gives `g` copies before the value is emptied | Blood lets no part of such a value outlive its place. `g` cannot reach the place, so it cannot tell | P |
| `fn(&mut T)` is Blood's `fn(mut T)`; one that is known where it is called is called directly | Blood takes the result of a call through a pointer for a view of its arguments | B, P |
| A `&dyn Fn` or a `Box` of one is a function parameter, as a closure of a known type is; one in a field or a tuple is passed beside it, and an `Option` of one is an `Option<()>` with the function beside it. One that the translator can't trace to its place is refused | Blood's functions that capture can be called and passed on, but not stored | B, P |
| A function or closure that takes a function with function parameters of its own is written out where it is called | A Blood closure can't call what it is given | P |
| A `&dyn Trait` is an enum with a view of each type that becomes one in the crate, and a function with a `match` for each method that is called. Where none becomes one, what uses it has no caller | Blood has no `dyn`. All implementations that can be there are known when the crate is translated | B, P |
| A function that takes a `&mut dyn Iterator` is written out where it is called | Blood's iterators have no common type, and there the iterator is known | B, P |
| The function of a struct that becomes a `&dyn Trait` is passed beside the object; one made from another type has a function there that is never called | It is known from the types which structs with a `&dyn Fn` implement the trait, and Blood stores no function | B, P |
| `option.map(\|x\| &x.function)` and `as_ref` of a function's box lead to the function that is known for the struct; a closure that does more to find one is refused | Nothing is computed there, so the function stays known | B, P |
| In a `let` of a tuple from a `match`, a `slice::Iter` that nothing has read is an `Option` of the slice, and `[].iter()` is `None` | Blood would tie what the items are put into to an empty list that is made there | B, P |
| Of a function that calls itself, an `Option<&T>` that it gives its own variable is an owned copy, and so are the items of a second `&mut Vec<&[u8]>` that it only adds to, cuts and searches | Rust's lifetimes say that these get into nothing the function is lent. Blood can't say it, and refuses the call | B, P |
| Alternatives that bind and can match the same value are refused under a guard | Rust tries the next one if the guard says no | B |
| A `Box<dyn Fn>` that a cell or list of a struct keeps has a type without a value, so its call is a panic that nothing reaches. Making one is refused | Blood stores no function. Most crates only pass such a struct on; all functions that could be there are known when the crate is translated | B, P |
| So has an `mpsc::Receiver`, and a lock around one. Making a channel is refused | Options that most of the linker's crates pass on have one, and only one crate makes it | B, P |
| A closure in a field of a generic struct is passed beside the struct as well | Its type names the closure, so it is always known | B, P |
| A `Condvar` is `()`, and a wait looks at its condition once: if it must wait, the program stops. A wait with a lock that threads share is refused | Blood has no such type. Without another thread nothing ends the wait, and Rust would hang | B, P |
| An `Arc<dyn Send + Sync>` or `Box<dyn Send>` is `()` | Nothing can be done with it but to drop it, and one of what must be closed is refused | B |
| An `Arc<dyn AsRef<[u8]>>` is a `Vec<u8>`, as an `Arc<[u8]>` is | Bald only reads the bytes. One made from a type of Bald's own is refused | B |
| A `dyn Any` is an enum of the types that become one in the package. Two that are one type in Blood, or one that must be dropped, are refused | Blood has no `dyn`, and an enum tells the types apart as `TypeId` does | B |
| Of an `Option<&mut T>` field, whether there is one stays in the struct as a `bool`; the `T` is passed beside it | As for such a parameter | P |
| A `&mut` field is left out of its struct and passed beside it as a `mut` parameter. A function that returns such a struct is written out | Writes go straight to the original, so no way out can lose one. Moving the value in and back fails if it holds a view | P |
| Such a struct whose `&mut` could refer to one of two places is refused, and so is exchanging two of them | The place is known only when the program runs | T |
| `let x = match … { … }; x.map_or(…)` with an `Option<&mut T>` for `x`: each arm that finds a reference runs the closure | The arms find different places, and Blood has no reference for all of them | P |
| `let [a, b] = list.get_disjoint_mut([i, j]).unwrap()`: `a` is the item, and `b` is taken out until its place is used again. Refused if the items hold views | Blood lends no two items of a list at once | B, P |
| An `Option<&mut T>` into an enum, for a `Copy` value, is a copy that the same lookup puts back. For another value the payload is taken out. A lookup that changes anything is refused | A part of an enum is no place in Blood. Rust lets nothing else touch the value meanwhile, so a second lookup finds the same place | P |
| An `Index` written by hand that only names a part is written out where it is used | Blood's `[]` takes only numbers | P |
| A `&mut` into a `Box`, or from an atomic's `get_mut`, takes the value out and puts it back | `std.Box` lends only a view | B, P |
| A `mut` variable that holds a `&mut [T]` is a list with two positions, which `split_off_mut` and an assignment move | Blood has no reference that can point elsewhere | R, B |
| `map.entry(k).or_insert(v)`, or what `get_mut` finds in a hash map, is an item of `std.Map.values_view_mut`. In a tree, or with references as keys, the value is taken out and put back, for `get_mut` only in a tree | A hash map lends the list of its values, but not if it holds views. A tree lends none | B, P |
| What a `let` took out goes back after the last statement that can refer to it | Rust's loans end there | R |
| A `&mut` binding that is only read is a view | Nothing has to be taken out and put back | P |
| A `&'static str` in a `Copy` type is a `str` of its own | Blood takes a copy of such a value for a view of what it was copied from | P |
| Iterator chains become loops | Blood cannot store a closure that captures | B, P |
| `lines`, a `split` by a text and iteration over a tree collect their items first; a `split` by a closure doesn't | Blood's own versions collect too. A closure can have effects, so it must not run early | B, P |
| A panic is a failed `assert` under `RecordAsserts` | It needs no `needs` clause on every caller | B, P |
| `catch_unwind(f).is_err()` runs `f` with `std.test.run_child` | A trap ends the process | B, P |
| A `catch_unwind(f)` whose panic can only go on to `resume_unwind` is `f()`. Other uses are refused | A trap ends the process where Rust ends it a little later: a second job that Rust still runs before that is not run, as with `join` | B, P |
| `u128` and `i128` are pairs of `u64` | Blood has no 128-bit integers | P |
| A constant with text inside is a function | Blood's constants hold no texts | P |
| `anyhow::Error` is a list of links, each with its text and its typed value; `&dyn Error` is the rest of that list, and one made from a reference to an error is a new list with a copy | Blood has failure types, but nothing that holds any error with its contexts. Bald finds typed markers in a chain, so text alone is not enough. What it shows and finds was learnt by running it | B, P, C |
| In that list, a value that holds a reference is only its type; `downcast_ref` to it is refused | Blood would tie the error to what the value refers to, and its text is already there | P |
| The text of an error is made with the error, not when it is shown | A link can then be shown without knowing its type. It differs only if a `Display` changes its answer | P |
| `PathBuf` holds Blood's `OsPath`; `&Path` and `&OsStr` are `[u8]`, and `OsString` is `Vec<u8>` | A name need not be UTF-8. Rust compares paths by component and skips a last `/.`, and `OsPath` does neither, so those parts are written here. They agree with Rust on every path of up to 5 of the characters `/`, `.` and `a`, and every pair of up to 4 | B, P |
| Files use `std.sys.Fs` and give `io::Error` with the code | Where Blood's answer differs, the file is looked at first: a missing tree, a directory removed as a file, a file listed or used as a directory. An error text that Blood does not know stops the program | B, P |
| An open file, a temporary directory and a value with a `Drop` implementation are dropped by a call at the end of its block and before each jump out of it. Moving a file or directory, or an `Option` or list of values without references, leaves an empty one, whose drop does nothing | Blood has no `Drop`. Its `defer` runs at the end of the Blood block, into which nested Rust blocks and closures are flattened | B, P |
| After a move of a type with a `Drop` implementation or of an enum its drop is left out, and a move on only some of the ways to it is refused, except where the last `if` or `match` of a function decides | Blood has no empty value of these to leave behind, and a flag beside each would hide the code | T, P |
| A panic runs no `Drop` implementation and leaves temporary files behind, so `catch_unwind` of a function that makes such values is refused | A trap ends the process without unwinding | B, P |
| `Duration` and `Instant` are nanoseconds in a `u64`, `SystemTime` in an `i64`; what does not fit stops the program | Blood's `Timestamp` holds the years 1677 to 2262, and its `Duration` is signed | B, R |
| `available_parallelism` is `std.os.cpu_count`, which leaves out a CPU quota of a control group | It is Blood's equivalent. Rust itself calls the number an estimate | B, R |
| `slice::from_ref` of a value that is not `Copy` makes a copy of it | Blood has no slice of one value elsewhere. A value with a cell or a drop is refused, so nobody can tell | E |
| `process::Child`, `renameat2` and file systems' numbers are refused | Blood's `exchange` takes only UTF-8, and it has no `statvfs`. Bald's libraries with a `Child` also need signals, process groups or sockets | B, E |
| `BufWriter` of a file or an output stream is written here, with Rust's rule for when it writes; around anything else it is refused. A box of one, or of a stream, as a `dyn Write` has the same type | Blood has a buffered writer of no file. Who reads the file meanwhile sees the same bytes, and a drop writes the rest | B, E, R |
| `File::try_clone` calls `fcntl` with Linux's number for `F_DUPFD_CLOEXEC` | Blood's own duplicate is private | B |
| An open file as a stream of a `Command` is refused | A child of Blood writes to a file only by its path, which it empties or appends to. In Bald, each such use needs a `Child` as well | B, E |
| `stdout()` writes at once, as `print!` does here | Rust holds back an unfinished line until it ends, is flushed or the program exits. What is written is the same | B, E |
| `fs::copy` reads and writes the file here | Blood's copy puts a new file in the place of the old one and refuses links; Rust writes into the file that is there | B, E |
| `fs::set_permissions` calls C's `chmod`, declared only in packages that need it | Blood's library changes only an open file, and a file need not be readable | B |
| `Command` runs with `std.sys.run_bytes_batch` or `run_raw_inherit`; other uses of its streams, and a changed `PATH` for a bare name, stop the program | Exit codes, signals, missing programs and 30 MB of output agree with Rust. Blood searches the parent's `PATH` | B, P |
| An `io::Error` made from a value holds a chain, as `anyhow::Error` does | Bald looks for a typed value in one | B, P |
| `RefCell<T>` is `T`, and `Arc<[T]>` a copied `Vec` | Blood refuses a change through a view | B, P |
| A struct with an iterator in a field that is itself an iterator is a set of variables, and its methods are written out where they are called | Its type would need one for the iterator, which Blood has not | B, P |
| A `flat_map` that is kept has its outer item in a variable, and makes the inner iterator of it at each step. A closure that does more than give a value is refused there | Blood ties an item to the variable of the list it is read from, so that can't point at the next list while the item is in use | B, P |
| `wait` for a cell that nothing filled is a panic | Rust waits for ever, for only one thread has the cell | R, P |
| A value with a `Clone` written by hand or a filled cell in it is cloned by a function made for its type, part by part | Blood's `clone` copies the structure, and takes no cells | B, P |
| A `RefCell` that changes through a reference, or that an `Rc` shares, is the number of a `std.hot` box. A borrow takes the value out and puts it back where Rust ends the borrow | Two `borrow_mut`s end the program in both. Two `borrow`s at once would do so only in Blood, and are refused | B, P |
| A `RefCell` borrow is refused where another one could conflict before it ends, by the scope that rustc gives its temporary | Rust panics there, Blood has no count of borrows | R, P |
| `if let` and `let` with an `else` are refused where their value makes a temporary with a `Drop` | Rust drops it before the `else`, a Blood drop stands at the end of a block | R, P |
| What an iterator goes over is evaluated where it is made if that could panic and its items could stay unread | Rust evaluates it there, a Blood loop only when it starts | R, P |
| A function that is written out in its caller is refused if a value with a `Drop` is left at its end | Its drop would come after more of the caller | R, P |
| A closure that `std` sorts or searches with is refused if it holds a cell or a `&mut` | Blood compares other pairs, and another number of them | P |
| `Arc` and `Rc` are a box and an id: a clone copies the box and keeps the id, which `ptr_eq` compares | Blood's `Shared` is linear, so whatever holds one would have to be used up on every path. A copy differs only if owners are counted, which is refused, or if the content can change, for which only a clone is refused | B, P |
| `ManuallyDrop<T>` is `T` if dropping a `T` does nothing, and is refused otherwise | The two differ only in the drop | R |
| A `tempfile::Builder` is only a prefix and a suffix, in one chain up to what it makes. `TempPath::keep` never fails | It can fail only on Windows | C |
| An `Arc<T>` or `Rc<T>` of what must be closed is a `T`, and a clone of one is refused | With one owner, it ends when its content does | B, P |
| An atomic is `std.sync.Atomic`; through a view, its operations are called in a small function | Blood refuses them on a view, but takes the view as a parameter | B, P |
| `OnceCell` and `OnceLock` of a small `Copy` value are a `Cell` of an `Option`; of another value, a `Cell` with the number of a `std.hot` box | Blood's cells take only `Copy` values, and `Shared` must be released by hand | B, P |
| One whose value holds references is an `Option` if it is a local that only its own function and closures look into. Any other has a copy that owns what the references refer to, and each look copies the value back | A `std.hot` box takes no views, and Blood changes no field behind a shared borrow | B, P |
| Such a value is refused with a cell in it, with an `Arc` of references, or with lists of lists of them, but for a short array | A copy would miss changes; Blood's `Box` takes no views, and a function returns no nested lists of them | B |
| A function that returns early what a cell has already runs its other statements only if the cell is empty, and looks once at the end | Blood ties a value that is taken out to both ways out | B, P |
| The value of such a box is taken out where Rust borrows it and goes back after the last statement that can refer to it. A function that returns a reference into one is written out | Blood lends nothing from a box but to a callback. This makes no copy | B, P |
| Refused meanwhile: a second cell with the same type of value, and calls that could look into one | It could be the same cell, and taking a value out twice stops the program | P |
| A box stays when its cell is dropped, and the program stops at 65,535 of them | Rust shows no difference: a value with a destructor is refused. The rest is only memory | B, P |
| A read-only `memmap2::Mmap` is a list with the bytes that the file has then, with the errors of a map. A file that is changed or cut while Rust maps it differs; where the function that maps it writes to it afterwards, it is refused | Blood's maps must be closed by hand, on every path | B, R, P |
| A `MmapMut`, `MmapRaw`, anonymous map or advice, a map of a device, and one that goes past its file are refused, the last two when the program runs | Such maps change, or end the program with a signal | R |
| `rustc_demangle::try_demangle` is written out in `runtime/demangle.blood`, after the crate's source (MIT), and shown with `{:#}` only | Blood has no demangler. Broken and very long names show the same text too: the pieces are the same, and the limit falls between them | R, P |
| A key with its own `eq` and `hash` keeps both, over an `FxHasher` | Blood's tables take any key with `Eq` and `Hash`. Only which keys are equal can be seen, as the order of a table is never used | B, R |
| `raw_entry` with a known hash is a plain lookup | Blood's tables hash every key themselves. The hash given must be the key's own, or Rust's table would be wrong too | B, C |
| `select_nth_unstable` sorts the list, and is refused if the list is read again | Blood has only sorts, and Rust doesn't say how it leaves the others | B, R |
| `bald_byte_search::find` is `std.bytes.find_byte_opt` | It asks the C library's `memchr` through pointers, or else the `memchr` crate | C, P |
| An iterator over a list of tuples that one loop reads becomes `for x in list` | Only so does Blood see that the parts of the items are views of the list. Other items need the type that a `for` can't give them | B |
| A `crc32fast::Hasher` is its value so far, for `std.hash.crc32_from`. `combine` is refused | It also needs the number of bytes | R, B |
| An arm of a `match` that finds a `MmapMut` ends in a panic | All that makes one is refused, so no program has a value of it | R |
| A tree whose keys have a `cmp` of their own uses it for `std.Ord`, if the key is `Copy` and holds no reference | Rust's trees ask the same function | B, P |
| `if a { &mut x } else { &mut y }` for a number keeps it in a variable, which goes back to the place that was chosen | Blood has no name for one of several places | P |
| An `Arc<Mmap>` is the number of a `std.hot` box, one for each file, so names that share a script don't copy it. The boxes stay, and the program stops at 65,535 of them | Rust shows no difference when a map goes away | B, P |
| What a function reads of such a map is copied into a variable of its own, only the range that is asked for. A function that returns a reference into one is written out where it is called. Keeping a part while a loop reads the next is refused | Blood lends nothing from what a number stands for. This costs an allocation for each read, and the whole file for each function that goes over all of it | B, P |
| Where a pattern takes a part out of a value, the arm for what does not match puts the value back in its variable, if Rust still uses it. Arms that take nothing, and those after a guard that takes a part, are a `match` of their own | Blood's `match move` takes all of the value whatever the pattern | P |
| A second owner of a value that can change is refused | Blood's `Shared` lends its value only to a callback, and must be released by hand | B, P |
| A call that changes a reader is written out while a view that the reader gave is still used, and a reader that moves then is made again from its fields | Rust ties such a view to the bytes, Blood to the reader | P |
| A `static` that can change is refused | Blood has no globals. A service can hold one, but every caller must name it, and it would complete no crate by itself | B, P |
| `env::remove_var` is refused | Blood's library cannot remove a variable. Bald does so only on Windows, in a function that other platforms' builds do not have | B, C |
| Iterating over a hash table, and a heap's `into_vec`, is accepted only where the order can't be seen: counts, sums of integers, `min` and `max`, `all`, `any` and folds that combine integers in one way, `retain`, loops that only add to numbers and sets, remove from tables, store under the key at hand or change that key's own entry, collecting into a tree, heap or other table, or into a list that is only measured, emptied, filtered or sorted whole before any other use. Every closure on the way may only give a value, and equal items must be the same | The order differs between the languages. If closures panic for several items, which panic comes first can differ | B |
| A set of keys that hash as the text they lend is a `std.Map` with nothing for values | Blood finds a key by another type's hash only in its maps | P |
| rustc-hash's hasher and twox-hash's 128-bit XXH3 (its scalar form) are copied line by line | Its results are stored and compared, unlike those of a table's own hashing | C |
| A failed assertion may show a `HashSet` that has `RandomState`; every other `Debug` of a hash table is refused | Rust itself shows such a set in a random order, so Blood's order is one that Rust could give | R, B |
| `decode_utf16` is translated only up to a `String`, over a list whose items come by plain conversions | Blood decodes all units at once, and Rust asks for none after a wrong one | B, R |
| A function is written out where it is called if it takes a closure that changes a reader, moves a reader made here and returns what that reads, or is lent an array that is a part of a list | Blood lends no value with a view in it to a function that it doesn't know, ties what a reader gives to the reader, and has no array inside a slice | P |
| `Vec::capacity` is refused, unless it only decides whether to `shrink_to_fit` | Blood's `Vec` has no such number | B |
| A tree with arrays as keys keeps each key in a type of its own with an order. Ranges, entries and the first or last key are refused | Blood's arrays have no order | B, P |
| A loop doesn't take a shared map out of its box to save the copy that each read of a name makes (about 55 ns) | What the loop calls reads the same map, and would not find it | P, C |
| A hash table whose keys are arrays is refused, but not one whose keys are structs with array fields, or whose own `hash` hashes the text that they borrow as; then that text is hashed | Blood's arrays have no `Hash`, and its `@derive` goes through them | P |
| `try_reserve` fails for sizes over `isize::MAX` and for 2^47 bytes or more | Blood's `reserve` ends the program, and no process has that much | P |
| `match` on a map's `entry` looks the key up where the entry is made, and again where it is used; a key type whose equal values can differ, or a part with a destructor, is refused | Blood's maps have no entries | P |
| A tree of references holds copies of what they refer to, so a tree with a cell is refused; a hash table holds the views | Blood's trees refuse views, and its hash tables take them | P |
| A range of a tree that Rust refuses stops with Rust's text; on an empty tree it stops with its own | Rust refuses it only if the tree has held something | R |
| `rs.text_at` reads a text for a kept iterator | Blood ties a view of `words[at]` to the turn of a loop that made it, and not one that a function returns | P |
| `Debug` of a `char` uses a table printed by Rust 1.100.0 | It follows Rust's Unicode tables | R |
| A `match` whose guard takes statements, or whose arm moves what its guard calls on, is a loop of one turn with an `if` for each arm | Blood's guards are pure expressions | B, P |
| A function is written out where it is called if a list of references made there is lent to it and it returns references | Blood takes the result for the list's, whatever the lifetimes say | P |
| `to_uppercase` uses a table printed by Rust 1.100.0 for the 103 chars that become several, and Blood's own for the rest | Blood gives one char for one; on the others it agrees with Rust | R, P |
| `hashbrown::HashTable` is a list of items with chains by hash, and an entry is the index of an item. Closures that do anything but give a value are refused | Rust doesn't say how often it calls them. Blood's map hashes the key itself | C, P |
| `bytemuck` reads and writes the fields where rustc's layout has them; the bytes are a copy. A cast to a type of greater alignment is refused | Blood shows neither the bytes of a value nor the address of a slice | C, R, P |
| `bstr`'s texts are byte lists, and `memchr` uses `std.bytes` | They do the same. Where they differ for empty needles, `rs` has a small function. A `Finder` is always its own copy of what it looks for, as its type doesn't say whether it is owned | B, C, P |
| `aho_corasick`'s packed `Searcher` tries every text at every place, and its `memory_usage` is the number that Rust gives with AVX2 | Blood has no search for many texts. The first place wins, then the first text, as measured. The number is only compared with a limit | B, E, R |
| `is_terminal` asks for the terminal's settings with `Libc.ioctl`, and `getrandom::fill` is `std.sys.Random` | That is what Rust does. Blood's `std` only has the size of a terminal, and nothing that says whether it is one | B, R |
| `foldhash`'s `RandomState` is `()`, and its `hash_one` gives `FxHasher`'s hash | Its numbers differ in each run of the Rust program, so no result can depend on them | R |
| `bald-name-table`'s hash has fixed keys, where Rust draws them once in each process | The keys are in a static that is filled later. Kevin Heavey approved this. No result may depend on the hash, but it no longer protects against symbol names that were made to have the same one | C |
| `mem::discriminant` is the number of the variant, from a `match`. Its `Debug` is refused | Blood doesn't tell the number, and Rust shows the value given to the variant | B, R |
| An immutable static with a computed value is written with the value that rustc computed; lists of other than bytes behind references inside it are refused | Blood runs no such function at build time, and lets no function return a view of a constant list | R, P |
| Each question whether the CPU has a feature is answered with no | Blood has no way to call the instructions, and Rust takes the same way on such a CPU. A test that compares the two ways compares one with itself in Blood | B |
| `serde_json`, `rustix` and `libc` are refused | They are too large for a helper and rest on traits or raw handles that don't translate. No crate waits for one of them alone | C |
| `bald_libm::pow` and `log2`, and Rust's `powf` and `log2`, call the C library | Bald wants glibc's results bit for bit, and `std.f64` differs in the last bits of some | C, P |
| A sum of floats starts at -0.0 and adds in order; a parallel one is refused | So does Rust's | R |
| A function that takes a closure which gives away what it captures is written out | Blood lets no closure do that | P |
| The address of what a `Cow` borrows is refused | A `Cow` owns a copy here | P |
| In tests, `ptr::eq` of bytes or texts asks whether they are equal, and stops the program where equal ones lie in two places | Values that Rust lends may be copies in Blood, and two clones of a Blood text share an address | B, P |
| A value whose struct has an `Option` of a function has none if the function that made it, and all that it calls, only ever writes `None` there | Otherwise the caller of a constructor such as `Image::parse` would not know what to pass beside it | C |
| An own `deref` that only gives a field is written as that field | It is the same place, and Blood ties what comes from a call to the call | P |
| `ptr::eq(a, b) \|\| a == b` for bytes or texts is `a == b`. A listed `if` with `ptr::eq` that returns early what the rest of its function finds is left out | The address only saves time; `src/same_address.rs` compares the text of that `if` | C |
| Another `ptr::eq` is refused, and so is a range of `char` around the surrogates | Small values are passed as copies, so addresses differ; Rust skips the surrogates and a range of numbers doesn't | R, P |
| A thread is translated only if it is joined where it is started: `rs.on_stack` runs a function that gets copies of what the closure captures | Bald uses it for a deep stack. A Blood thread captures nothing and takes and gives nothing that holds a view; with no code beside it, nothing can change what was copied | B, R, P |
| A `&[T]` field is a `Vec<T>` in a struct that a function pointer may change | Blood lends no struct with a slice in it to a function that it doesn't know | P |
| A text parameter whose lifetime is nowhere else in the signature is `str`, not `view str` | Rust shows that the function can't store or return it, which Blood asks of the caller otherwise | R, P |
| A function is written out where it is called if it takes `&mut &[T]` or `&mut &str`, if it points a view in a lent struct to a part of that view, also through a `&mut` that a pattern binds, or if its `'static` result comes beside something of the caller's that it may change | Blood takes the new view, or the result, for one of what is lent, whatever `from {}` says; on a variable of the caller's it sees that they are apart | P |
| A function that returns references found by a tree's `range` is written out where it is called | Blood takes them for views of the bounds | P |
| A closure that leads back to the function it is written in is refused | Blood allows no such callback (`bad_callback`) | B, P |
| A list with a named constant that leaves its function has the constant's value written in | Blood keeps only a list of literals after the call | P |
| What Blood rejects is listed by `check.py` with the Rust function's place, and the crate stays `build` | The translator needs no Blood to run; `origins.tsv` says what each Blood function was written for | T |
| `check.py` builds with `--symbols` | Rust's test programs keep their symbols, and one test reads its own file | B, C |
| `remove` on a hash table with references as keys is `shift_remove`. A `&mut` to a list or text there puts an empty one in its place until it ends. It is refused on a hash map with references as values, and so is pushing a part of a popped reference back to its list | Blood's `std` doesn't compile with views there, and Blood ties what was popped to the list | P |
| A function that takes a closure says with `from` which arguments its result refers to, by Rust's lifetimes | Else Blood ties the result to whatever the function may change | R, P |
| A function that gives an `Option` or `Result` with a view, and changes something the view can't come from by Rust's lifetimes, is written out if that is changed again. So is one that ends in a list of literals | Blood ties the view to what is changed and heeds `from` only for a view by itself; it returns no view of a list that is written in the function | P |
| A loop counts through a list of structs, and takes `list[i]`, if views of the items are kept | Blood ties those to the variable of `for x in list`; with texts it is the other way around | P |
| A text that `find` gives from a list in an item of a list is a copy, unless it can leave the function | Blood ties a view of it to the loop | P |
| A list that a parameter lends to a struct is read by the parameter's name where another field of the struct changes later | Blood ties what is found by the struct to all of the struct | P |
| Operands get names of their own where one of them can change what another one reads, by a `mut` or by a cell, and the code would not use each once and in order. An assignment reads its value before it finds its place | Rust evaluates each once and in order, and Blood an assigned place first | R, P |
| What a loop or a kept iterator goes over gets a name if it is found by something that changes meanwhile | Rust finds it once, and a loop that counts would find it again | R, P |
| An index that changes something, or that a call gives where a name is bound to the place, gets a name | A place can be read more than once | P |
| The functions for `Debug`, equality and order are made per Rust type if a `char` or path is in it | Blood has the same type for a `u32` or list, which looks and compares differently | P |
| `collect`, `sum` and so on of a `zip` whose first part changes something or can panic is refused, unless both parts are read by position | Whether Rust evaluates one item more of it depends on what uses the `zip` | R, P |
| Where both parts of a `zip` have `TrustedRandomAccess`, which rustc tells, the first one ends before the item that the second one lacks | `std` reads them by position, and evaluates no item more | R, P |
| Such a `zip` is refused if items that show are skipped in a part | `std` evaluates them with the first pair, so not at all if there is none | R, P |
| `fuse` is refused after `scan`, `map_while` or an iterator of one's own, or if a `zip` in it still evaluates items | Those can go on after their end | P |
| A kept `chain` is refused if its first part can go on after its end, and `skip` of such a `flat_map` | Rust never asks that part again; `nth(0)` of a `flat_map` does | R, P |
| A reversed `zip` of slices ends at the shorter one; other parts of unequal lengths panic | Rust evaluates the surplus of the longer one first | R, P |
| An argument that Rust copies is copied if another argument is lent the place that it is in, or changes it | Blood lends a function every struct, list and tuple | P |
| An array or list that an iterator takes by value is copied if its place changes after that | Rust has taken it by then, and Blood would look at the place | P |
| The minus before a cast or call of a number is written with parentheses | Blood reads `-300i32.to_u8()` as a call of a negative number | P |
| `&mut { x }` of a `Copy` value lends a variable of its own, and a `move` closure that changes a part of such a value keeps the whole of it in one | Both change only their copy; Blood would change `x` | P |
| A closure that borrows through a `&T` variable keeps that reference in a variable of its own if the variable changes afterwards | Rust borrows from what it refers to when the closure is made | P |
| An iterator that is one of two is refused if a guard, or making the iterator, could be observed | It is written as two values, so both would be evaluated | P |
| `eq` of two iterators with `TrustedLen` compares the lengths before any item, where evaluating the items shows or can panic | `std` does | R, P |
| `next_back` of an iterator that skips, takes or steps with a count is refused | The count is for items from the front | P |
| `mem::swap` and `mem::replace` of `&mut` variables are refused | Such a name is a place in Blood, so the values would be swapped | P |
| Text checked in a loop and kept after it stays rejected | Blood has no view of bytes as text, so the checked text is a copy that ends with the loop's turn | P |
| A name from a pattern in a condition is a copy or a view of its own where its place, or a variable or index on the way there, can change later | Rust finds the place once, when it matches | R |
| A capacity is checked with `rs.capacity` unless it is a literal or a length | Rust panics at one that is too large, Blood takes any | R, P |
| A constant list of structs with lists of references is refused | Blood keeps none after the function that stands for it | P |
| Such a function that calls itself is refused, and so is `&[]` put into a list in a lent struct | There is no caller to write it into; Blood ties the empty list to the function | P |
| `src/arena.rs` replaces the functions of `bald_arena_core` and `bald_input_storage` that keep a value, by path, with `std.slice.new` under `needs { std.mem.Arena }`. | Raw memory has no Blood form, and an arena is what Blood has for it. With the next row, the one exception to translating Bald line by line. | A, B, P |
| `src/image.rs` extends that exception to the safe functions of `bald_parallel_write::image::ImageMut` and to `append_bytes`, by exact path: an image is the `[u8]` behind it, and appending is `extend_from_slice`. The message of a wrong index is kept. `shared` and `from_shared` are refused. | An image is a slice in all but that message, and `append_bytes` gives the same bytes with any number of threads. Several writers at once are raw memory. | A, R |
| `src/arena.rs` replaces the functions of `bald_arena_core` and `bald_input_storage` that keep a value, by path, with `std.slice.new` under `needs { std.mem.Arena }`. | Raw memory has no Blood form, and an arena is what Blood has for it. The one exception to translating Bald line by line. | A, B, P |
| `LazyRowSource::rows` builds its rows at each look, and `Records::get` the record of a library's symbol | They only remember what follows from fields that never change. Blood's cells take no views | B, P |
| References to records in a list or map that a cell keeps are lent with new rows in the arena at each look | The cell owns a copy, and Blood lets no view of a temporary record out | B, P |
| A `transmute` or pointer cast that changes only lifetimes is the value itself | Blood has no lifetimes to name, and checks itself how long a view is used | B, P |
| A `#[track_caller]` function that uses `Location::caller()` has one more parameter with the text of that place. As a function value it is refused | Blood has no such attribute | B, P |
| It lists these crates' structs and functions with their types, and stops if Bald's differ. | A replacement by name would hide a change in Bald. | A |
| Their fields without a Blood form are left out. Reading one, or giving it anything but its default, is refused. | Most crates only pass the storage on, and nothing they can observe is in these fields. | C, T |
| So are the fields of two other structs in which a link records its inputs. | Few crates record or take any; the rest only pass the structs on. | C, T |
| So are the catalog of archive indexes and the reservation of an output. A value given to such a field may only be empty, or have no effects. | Many crates have them in their structs, and only a few functions look into them. | C, T |
| A field with a lock of references, or of what must be dropped, or that is a reference to one, is left out of its struct. It may only be given an empty or `Copy` value without effects, and what looks into it is refused. | Blood's locks can't hold these, and most crates only pass the structs on. | B, T |
| So are the reservation of an output, whose `Drop` was checked by hand, and a cell that is filled once with a value that has a cell and references, or must be dropped. | As above. | C, T |
| A `SeededOnce` of a storage is a cell that is filled once, without its seed. What fills it may only ask the storage for memory, and is refused otherwise. | The cell keeps a copy of its value, and the storage only owns the memory that the value refers to. | C, T |
| A static cell that is filled once, starts empty and is only ever looked at reads as an empty one. A function that fills it counts if anything that the crate shows leads to it; one of a dependency that the crate neither uses nor shows does not. | No user of the package can run such a function. | R, T |
| What the storage keeps ends with the program, not with its last owner. A value whose end does something, or that can change there, is refused. | Only an effect at its end, a `Weak` or an address could show the difference, and those are refused. | C, P |
| `ShortBytes`, a slice packed for its size, is a `[u8]`. `nul_len` is a search for the first zero byte. `ObjectFile::section_name` is `c_str` of the header's name. | Each uses raw memory only to say this about a slice, and shows no address. The table above stops if their types change. | C, T |
| A `HashTable` in `ArenaAlloc` is one like any other. The allocator must be made for the table. | It only says where the table's memory is, which nothing observes. | C |
| `MachoObject::parsed_index` is `None`. | It finds a symbol by its address, only to look up what the parser found out about its name. Without it the same is worked out from the name, which nothing in Bald changes. This costs a search and a hash per name. | C |
| `VersionScript::classify_global` classifies each name again, by the closure that it begins with. | Its memo is found by the address of the table, in raw memory, and only repeats what that closure gives for the same name. This costs time where a name is asked for twice. | C |
| An `ObjectFile` with lengths of section names from elsewhere than `bald_input_parse` or another object is refused, unless there are none. | `section_name` looks a length up by the header's address. The parser measured them with `c_str`, and nothing in Bald changes a header's name. | C |
| A value kept in a loop is refused if a variable from before the loop holds views in something, such as a list. | Blood takes the arena's slices of all rounds for one place, and lets no list with one take another. | P |
| A parameter that is `&dyn Fn` or `&mut dyn FnMut` is a Blood closure | Every `Fn` parameter is one already | B, P |
| `&&mut T` is read as `&T` | Nothing changes behind a shared reference | R |
| `iter_mut().find(f)` as a place, and `and_then` with a lookup in its closure, are loops and `if`s that keep the index | Blood has no `mut` reference as a value | P |
| A `&mut` that a `match` or `if` gives runs its arms as statements, which keep the indices, if all arms lead to one place but for these. Otherwise it is refused | Then the place has a name, and nothing is copied | P |
| The index of a `&mut v[i]` in a variable, a value or for a closure is checked where that is made, unless the next line uses it first | The variable is only a name for the place in Blood; Rust panics there even if it is never used | R, T |
| An enum can carry structs with a `&mut` field if each struct refers to one place only | The places are known then, whichever variant it is | P |
| A parameter with such structs deeper in it takes the places of all of them beside it. One that can hold two of a type at once, as a list or two fields do, is refused | The places are known by the struct's type, and two `&mut` never refer to the same one. Only one variant of an enum is there at a time | P, R |
| A pattern that takes a `&mut` field out of a struct gives the place that the field refers to | Nothing is copied, and a write reaches the original | P |
| Text that a branch of an `if` checks is kept in a variable before the `if`, if the value can refer to it | Blood lets no view leave the block of what it is of | P |
| A loop over a list whose items another list refers to goes over `list[..]` | Blood takes a loop over the list itself for one that could move its items | P |
| `collect` into a type of the crates is a call of its `from_iter`, written out | That is what Rust calls, and Blood has no type for the iterator | R, P |
| `f(x)?`, where a function of the crate gives a `Result<&mut T, E>`, is written out in the caller, if both have the same error | The same; the function's early errors become the caller's `return` | P |
| A parameter `Option<&mut T>` is a `bool` and a `mut T` beside it, which gets an empty value for `None` | Blood has no `mut` reference as a value; the function changes the `T` only if it is there | B, P |
| `x.as_mut()` as such an argument, or a field picked by `map`, takes the value out of `x` for the call and puts it back before the result is used. Other uses are refused | Blood lends no part of what an `Option` has; the borrow lets nothing else touch `x` until then | P |
| `first_chunk_mut` copies the array and puts it back | Blood has no array inside a slice | B, P |
| A tree of structs with references holds copies that own what they refer to, made by two functions for each type | Blood's trees refuse views | P |
| A field `Vec<&mut [T]>` is a list of lists, and nothing may put a `&mut` in it or take one out | The list would own a copy, so changes would be lost | P |
| `let rows: Vec<&mut [T]> = x.iter_mut().collect()` is the iterator itself, if `rows` is named once, on every path, the iterator reads only `x` and its closures do nothing else. If one of them panics, it does so when its row is used | Nothing else can read or change `x` while the rows are in use | R, P |
| `Wrapping<T>` is `T` | All the code wraps already | B, P |
| The hashers of `twox_hash` keep what is written until the end | The result is the same as in parts | C |
| `fmt::Arguments` is the finished text, made where `format_args!` stands; one shown with a width is refused | Blood has no unfinished text. The arguments are read in the same order, and only what `Display` does later could differ | B, C |
| A hash key with an array inside a tuple or array is wrapped in a struct with `Eq` and `Hash` written out | Blood has neither for arrays, and lets only the type's own package add them. No hash is visible | B |
| In a `match` that takes its subject out, an arm with a guard and the next one for the same variant are one arm with an `if` | Blood takes no guard where an arm moves a part out | B |
| An arm that took its subject out may give the place another value in a branch of its last `if` or `match`. Each other branch then ends with the statement that puts the old value back. Refused elsewhere | Rust ends the borrow there, and the old value must not come back | R, T |
| A value that was taken out for a `&mut` goes back where its old place is used again in the same block, with what was taken out of it before; on some ways only it is refused | Rust has ended that borrow and all made from it there | R, T |
| A tuple with a `&mut` in a variable is a variable for each part. Using it as a whole is refused | Blood has no `mut` reference as a value | B |
| `if`/`match` that gives a `&mut` gives the number of the place; the value is copied or moved out and put back, a part of a list with `to_vec` and `copy_from` | A `mut` parameter is Blood's only reference that can change something | B, P |
| A parallel iterator runs its closures with `std.tasks.par_map`, `run_workers`, `par_for`, `parallel_for` or `par_for_chunks_mut` and puts the results together in the order of the items | Rayon keeps that order too. If several items panic, Rayon raises the first in order, and Blood prints the first in time | B, R, P |
| It is a loop where a closure changes or moves what it captures, gives back a view, leads back to the function it is in, or both changes a list and gives results; so are `any`, `all`, `find_first` and `position_first` | Blood lets no task do that, and its tasks don't stop at the first hit. Rayon may run every item on one thread, so it could have done the same | B, P |
| `join` is `all` where both sides can be tasks. Other joins, and the tasks of a `scope`, run one after the other, each as soon as it is spawned | Nearly all of them change what they borrow | P |
| `fold` and the `_init` forms make one state for each task, or one for all in a loop | Rayon makes one wherever it splits the items, so callers can't rely on their number | R |
| Parallel sorts are Blood's sorts | Blood has none that is parallel. The stable ones give the same order | B, P |
| A `ThreadPool` is a number that `install` gives to `Tasks.width()`; its other options are refused | Blood has one pool | B, P |
| `current_thread_index().is_some() && c` is `c` where it only chooses between the same iterator with and without Rayon | No caller can see which it was | R, P |
| `find_any`, any other use of `current_thread_index`, a sum of floats, `spawn` without a scope, `broadcast` and `yield_now` are refused | They show the threads or how Rayon splits the items | R |
| `in_blocking_section()` is `false`, and a section from which parallel work can be reached is refused | Rayon panics there. The calls are known, so nothing has to be counted when the program runs | R |
| `Mutex` is Blood's `Mutex`. A guard that a `let` takes is the block of `with`, up to the end of the guard's block; the lock is used up at each exit of its own block | Blood's lock is linear and lends its value only to a block | B, P |
| No lock is ever poisoned, so `lock()` and `into_inner()` are accepted only with an `unwrap`, `expect` or `unwrap_or_else(PoisonError::into_inner)` | Only a panic poisons one, and a trap ends the process | B, R |
| A function that calls a given closure under a lock, such as `bald_par::Mutex::with`, is written out where it is called | Blood refuses to pass a closure parameter on into `with` | P |
| A lock of something that refers to a value or must be dropped, a reference that comes out from under a lock of lists that threads may share, one that moves on some paths only before more code, a `return` under a lock and a guard that moves are refused | Blood's lock holds only what may cross to another thread, must be used up on every path, and can't be left early | B, P |
| Where a lock gets a function refused because what holds it would be linear, the package is translated again with locks of that type as cells with the number of a `std.hot` box. A guard takes the value out, and each exit of its block puts it back. This is kept if more tests, or else more functions, are translated | Lists, options and closures can then hold it. Blood lets no task or thread have such a cell, so only one user at a time can have the value | B, P |
| A guard that no variable keeps is one of a lock that is a cell, and goes back at the end of its statement or condition. One in an `if let` or `let` whose `else` may lock, or left of an `=` whose value may, is refused | Blood's `Mutex` lends its value only to a block. Rust ends the guard before that `else`, and takes the lock after that value | B, P, R |
| Such a lock with `None` has no box, and one that its own thread takes twice stops the program | There may be more than 65,535 objects, most of them without a value. Rust waits for ever | B, P, R |
| An enum with a value in it that has a cell gets a type parameter for each part. A pattern names nothing; a function for each part lends it. In an `Option` or `Result`, a pattern that refers to a cell or such a lock is refused | Blood clones an enum that a pattern takes a part of, and clones no cell. It only lends a part whose type is a parameter | P |
| A clone of an `Arc<Mutex<T>>` is refused | Blood's `Shared` must be used up by hand on every path | B, P |
| `thread::scope` is Blood's `scope`, each thread a `fork` that calls a function with what the closure captures, and a `join` is `Task.join_ok`. The threads that nothing joins are joined at the end | Each `fork` gives a linear task. A panic in one ends the process, as it ends the test in Rust | B, P |
| A list of threads is joined whole where the program starts to go over it | A thread does nothing else that shows, so the order of the joins doesn't either | P |
| Threads may share something that changes only if one thread runs alone, or if all changes in reach are atomic operations of one kind whose results nobody uses; a thread may call no service, such as printing or files, but may read a file at places it gives | Otherwise the result could depend on the order of the threads | P, T |
| A thread that owns a value it captures, or whose failure is looked at, and `thread::spawn` without a `join` are refused | A `fork` only borrows, a trap ends the process, and the thread could outlive its function | B, P |
| `&[u8; N]` up to 64 bytes is passed as the array | Blood makes no view of an array from a slice, and the records of file formats fit | B, C |
| A `LazyCell` in a variable is an `Option`, filled at each place that reads it | Its closure is known there, so it is written out | B, C |
| `BString` and `BStr` are `Vec<u8>` and `[u8]`, with `bstr`'s `Debug` in the runtime | They are bytes, and only how they are shown differs | A, C |
| `bytemuck` reads and writes a record field by field, at the offsets that rustc gives; a record with gaps is refused | Blood shows no bytes of a struct | B, R |
| Pairs from a hash table may go into another one if their keys stay the same | No two are equal, so none replaces another | C |
| A variable that gets a struct later is an `Option` that lends it | Blood has no empty value of such a struct | P |
| Of two cells whose values are in use at once and that may be the same one, the second look compares them and refers to what the first took out; a third such cell is refused | A value can be taken out of its cell only once | B, R |
| While a value is out of its cell, a closure of the caller may run if nothing that any caller names in it looks into such a cell; a caller that has the closure in a variable stands for all that it calls | Blood runs such a call, and it would find the cell empty | B |
| A `Weak` is `()`, its `upgrade` is `None`, and `downgrade` is refused | So each comes from `Weak::new`. Blood's `Arc` here has no count of owners, and could not say when a value ended | B, P |
| `retain` of a table whose keys are references makes a new table | Blood's `remove` takes no views as keys | B |
| What a function with early ways out gives has a function in it only if each way out gives that same one, a parameter of the function around it, or none | Blood has to know which function a call means | P |
| A `deref` that only gives a field of a struct with a function in it is that field | Blood loses track of the functions that would go with the call | B |
| A key of more than four parts is a struct with `Eq` and `Hash` written here | Blood has neither for longer tuples | B |
| A `for` over a hash table is translated if its body only writes one constant into items of a list | The result is the same in every order | C |
| An entry in the value of another entry takes that value out of the outer map, and puts it back | Blood changes no map behind a view of its values | B |
| A constant with lists in its items is written in each function that uses it | Blood takes no list of lists in a `const` or as a result | P |
| A local list of `&str`, some of them checked in a loop, owns its texts if it is only pushed to, searched and counted | Blood takes the texts of all turns for one place. The copies don't show | P |
| A function is also written out where it is called if its result would seem to view what ends there: an array given away in a loop, a part of what an arm finds, copies of a tree's items, or a constant list of lists | Blood ties a result to its arguments by their types | P |
| An item that is a copyable value with views in it is changed with `fill` on a range of one | Blood takes the views in the old item for views of its place, but not across a call | P |
| A loop whose items own what the function keeps views of goes by index and uses the place `list[i]`, except for texts that an item has itself | Blood ties such a view to the variable of the loop; with the texts it is the other way round | P |
| A call that changes something with a list, beside a struct with views that the code after it changes, is written out | Blood takes it that the list has those views then, whatever its type | P |
| A function that gives a `&'static str` in a `Result` or `Option` is written out, with all that it calls, where it is lent a value of a function that passes the text on | Blood heeds `from {}` only for a text by itself | P |
| `AhoCorasick::find_overlapping_iter` is the usual automaton in the runtime, with its matches in the crate's order: by end, then the longest | Blood's std searches for one text at a time | B, C, P |
| `try_cast_slice(bytes).map_or_else(\|_\| copy, Cow::Borrowed)` always takes the copy; other casts that must be aligned are refused | Rust doesn't say where bytes lie, so the program is right either way. Only whether it is borrowed can tell | B, C, P |
| The distance between the addresses of two slices of bytes is asked of C, and stops the program if the one doesn't begin in the other. An address by itself is refused | Blood shows no address, and what Rust shares may be a copy here | B, P |
| The value of a computed `static` is written from the bytes that rustc computed | Blood computes no such value, and the bytes say exactly what it is | R, B |
| `capacity` is translated only in the size of a new list, as the length | Blood gives no capacity, and Rust promises only that it is not less | R, B |
| A function that returns groups of `as_chunks` is written out at each call. Lists that its result views share one variable | The groups are copies in Blood, and it takes views of two variables in one value for views of either | P |
| The body of a loop over a list of `&mut` is written out once for each | Blood has no such lists | B |
| `let base = self.base` for a view, in a function that changes other fields, stands for the field | Blood takes the variable for a view of the struct | P |
| A reserve that runs only where a list has too little capacity is left out, with the question | Blood gives no capacity, and neither the question nor the reserve can be seen | R, B |
| A tuple parameter with a `&mut` in it becomes one parameter for each part | Blood has no `mut` in a tuple | B |
| A function value that gives a `&Range` gives a copy of it | Blood lets it give no view of a part of its argument, and nothing changes the range meanwhile | B, P |
| `len` on an iterator of the crate that says only its `size_hint` calls that, and checks that both bounds are the same | That is what Rust's own `len` does | R |
| A part of an enum that is changed in place is moved out by a function and put back at every exit; so is what `Cow::to_mut` lends. Refused in a list if the enum holds references | Blood lends no part of an enum, and swaps no value with a view in it | B, P |
| A function that changes one field of a struct it is lent, while it has views out of others, is written out where it is called | Blood takes those views for views of the whole struct, unless the struct is a variable there | P |
| A `&mut &T` chosen by a `match` is a number: it is read by a copy of the view, and the one write goes to the place itself. Other uses are refused | Blood takes the view for one of the struct with the places | P |
| `if c { (Some(a), None) } else { (None, Some(b)) }` with iterators is both iterators, one of which stops at once | Blood has no type for either, and nothing shows until an item is asked for | B, P |
| The `simd` feature of `bald-coff-directives` is left off | It needs `fearless_simd`; the crate has the plain path for this, with the same result | C |
| Numbers that the closure of a search reads are declared at the start of a function that is given a closure itself | Blood takes one that is declared in a loop for unset at a later call of the given closure | P |
| Where a reference to a part of an enum leaves an arm with others in a list or tuple, out of a box, or through a call, a function written for each variant gives the part of an enum that an arm finds | Blood ties a view from an arm to the variable of the arm, but not one that a function returns `from` the enum | P |
| A list in a field of what a call gives has a name before an item of it is read, where the function returns references | Blood lets such an item leave the function only then | P |
| Items that own a list of references and are taken in turn with another iterator are copied, not popped | Blood takes what a popped item holds for a view of the list that it came from | P |
| A function that only puts its arguments into a struct with references is written out at the call, if the caller returns references | Blood takes the struct for a view of the arguments | P |
| The values of a map are opened for a change after the last line that reads another field beside the map | Blood takes the open values for all of the struct; until then the same list is only read | P |
| A `Cell` of what can't be copied is a `rs.RefCell`, whose `replace` does what `set`, `take` and `replace` do | Blood's own `Cell` holds only `Copy` values | B |
| The value of a lazy `static` is worked out at each use. Refused if its function does more than give a value, if it has a cell or must be dropped, or if a reference into it is returned and the function can't be written out where it is called | Blood has no globals, and nobody can tell one such value from the next. In Bald they are search patterns and small constants, so the time doesn't matter | P |
| `slice::Iter` in a struct or a result, and an iterator that gives copies, is a view of its list with two positions | Blood's own has no position that can be copied | B |
| `c.then(\|\| iterator).into_iter().flatten()` is that iterator, which stops at once if `c` is false | Nothing else of the `Option` is seen | P |
| `if c { return a; } b` is `if c { a } else { b }` where the result refers to an argument beside a `mut` one | Blood takes the early result for one that outlives the change in `b` | P |
| The `next` that the closure of a `LazyCell` calls is written out if the value refers to its items | Blood takes them for views of the iterator, which ends with the closure | P |
| The places that the `&mut` fields of an enum refer to go beside it, as for a struct; another variant gets empty ones, which nothing reads | Blood has no fields that refer to something that changes | B |
| `bald_parallel_write::Runs` is a loop over the runs, which checks the length of each before it takes the items. A `Vec<Vec<&T>>` that a function only goes over is lent, and its items are copied | Blood's tasks can't each fill a part of one list, and Rust leaves open which wrong length is found first. The views in a list that was given away end with it | B, P |
| An enum of two iterators, one an `Option`'s, whose `next` only asks the one in it, is both, one after the other, of which one gives nothing | Blood has no value for an iterator; one that does more in `next` is refused | B |
| `Cow<str>` is equal and hashes by its text, and where that text lies is refused | It is always a copy in Blood | B, P |

## Rejected alternatives

- **Source text or `syn`:** it would need its own type inference and trait
  resolution.
- **MIR:** drops and order would be exact, but structure and names are gone and
  references become raw pointers, so the output would not be readable. It remains
  an option for crates that use raw memory.
- **A Blood package for each crate:** generic functions would have to be written
  into their caller's package anyway, and which types they get is known only there.
- **Rust generics as Blood generics:** Blood's traits differ in coherence, defaults
  and associated types, so each use would need a proof that both choose the same
  implementation.
- **Translating `std`:** its collections rest on raw memory.

- **`anyhow` as `fails { … }`:** each function would list every error below it, and
  Bald passes errors as values, adds contexts and looks inside them.

## What counts as done

Nothing but a benchmark is refused, the package builds, and every Rust test gives
the same result in both languages. A crate whose tests are missing or all ignored
is not counted. [T]

A function that depends on its caller, and has none in its crate, must be
translated with the types of a call in another crate. If that call is in
translated code, the function is part of that crate's package, which must build.
If the caller is refused, what it calls goes into a package of its own, with the
types that rustc gives for the call. Either way Blood must accept the function
and all that it calls. Whether a test runs it is not checked, and nothing runs
one whose callers are all refused, so `check.py` counts those crates apart too.

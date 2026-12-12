symbols.iter().filter(|symbol| !(*lazy && matches!(symbol, LazySym::StrongUndef(_) | LazySym::WeakUndef(_)))).count()

//! LLVM spellings come from wasm-ld 23's name section, using the same 14,966
//! symbols as the GNU corpus. scripts/wasm-demangle-corpus.py reproduces it.
use std::io::Read;

#[test]
fn corpus_matches_wasm_ld_23() {
    let compressed: &[u8] = include_bytes!("data/wasm-ld-23.tsv.zst");
    let mut text = String::new();
    ruzstd::decoding::StreamingDecoder::new(compressed).unwrap().read_to_string(&mut text).unwrap();
    let mut count = 0;
    for line in text.lines() {
        let (symbol, expected) = line.split_once('\t').unwrap();
        let actual = bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).unwrap_or_else(|| symbol.to_owned());
        assert_eq!(actual, expected, "{symbol}");
        count += 1;
    }
    assert_eq!(count, 14_966);
}

#[test]
fn llvm_special_names_and_template_spacing() {
    for (symbol, expected) in [
        ("_Z1fIJiiEEvDTsZT_E", "void f<int, int>(decltype(sizeof...(int, int)))"),
        ("_Z1fIXsPiLi1ELi2EEEEvv", "void f<sizeof... (int, 1, 2)>()"),
        ("_ZN3BoxIS_IiEE1fEv", "Box<Box<int>>::f()"),
        ("_ZTH1x", "thread-local initialization routine for x"),
        ("_ZTW1x", "thread-local wrapper routine for x"),
        ("_ZZ1fvENKUlvE_clEv", "f()::'lambda'()::operator()() const"),
        ("_ZZ1fvENKUlvE0_clEv", "f()::'lambda0'()::operator()() const"),
        ("_ZZ1fvEUt_", "f()::'unnamed'"),
        ("_ZTT1D", "VTT for D"),
        ("_ZTC1D0_1B", "construction vtable for B-in-D"),
        ("_ZTv0_n12_N1D1fEv", "virtual thunk to D::f()"),
        ("_ZThn8_N1D1fEv", "non-virtual thunk to D::f()"),
        ("_Z1fv.cold", "f() (.cold)"),
        ("_Z1fDv4_i", "f(int vector[4])"),
        ("_Z1fDn", "f(std::nullptr_t)"),
        // LLVM numbers no reference temporary, and its seq-id is optional.
        ("_ZGRL1x_", "reference temporary for x"),
        ("_ZGRN1a1bE0_", "reference temporary for a::b"),
        ("_ZGRN1a1bE_", "reference temporary for a::b"),
        // A data name's encoding ends at a clone suffix too.
        ("_ZL1x.rel", "x (.rel)"),
        ("_ZN1a1bE.cold", "a::b (.cold)"),
        // Parameters keep their mangled spelling; `decltype` takes no space.
        ("_Z1fIiEvT_PDTclfp_EE", "void f<int>(int, decltype(fp())*)"),
        ("_Z1fIiEvT_PDTclfL0p0_EE", "void f<int>(int, decltype(fp0())*)"),
        ("_Z1fIiEvT_PDTclfL0pK_EE", "void f<int>(int, decltype(fp())*)"),
        // A vendor type transform (libc++'s `__remove_cvref_t` and the like)
        // takes one type, and is a substitution candidate.
        ("_Z1fIiEvu14__remove_cvrefIT_E", "void f<int>(__remove_cvref(int))"),
        ("_Z1gu5myextIiES_", "g(myext(int), myext(int))"),
        ("_Z1hIJiiEEvu6__packIDpT_E", "void h<int, int>(__pack(int, int))"),
        ("_Z1fu8__int128", "f(__int128)"),
        // A vendor qualifier, such as Swift's calling conventions, follows the type.
        ("_Z1fPU9swiftcallFviE", "f(void (int) swiftcall*)"),
        ("_Z1fRU9swiftcallFvPU19swift_async_context1AE", "f(void (A swift_async_context*) swiftcall&)"),
        ("_Z1fU9swiftcallPFviE", "f(void (*)(int) swiftcall)"),
        ("_Z1fPKU3extFviE", "f(void (int) ext const*)"),
        ("_Z1fPU3extA3_i", "f(int [3] ext*)"),
        ("_Z1fM1AU3extFviE", "f(void (int) ext A::*)"),
        ("_Z1fPU3extKi", "f(int const ext*)"),
    ] {
        assert_eq!(bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).as_deref(), Some(expected), "{symbol}");
    }
}

#[test]
fn expression_types_keep_llvm_substitution_numbers() {
    assert_eq!(
        bald_itanium_demangle::demangle_llvm(b"_Z1qI1XEDTclsrNT_1BIS1_EE1ffp_EES1_").as_deref(),
        Some("decltype(X::B<X>::f(fp)) q<X>(X)")
    );
    assert_eq!(
        bald_itanium_demangle::demangle_llvm(b"_Z2szIiEDTplszfp_atT_ES0_").as_deref(),
        Some("decltype(sizeof (fp) + alignof (int)) sz<int>(int)")
    );
    assert_eq!(
        bald_itanium_demangle::demangle_llvm(b"_Z7newexprIiEDTcmcmnw_T_Ena_A2_S0_EcvPS0_LDnEES0_").as_deref(),
        Some("decltype(new int, new[] int [2], (int*)(nullptr)) newexpr<int>(int)")
    );
}

/// An ABI-tagged constructor, destructor or conversion with template
/// arguments has no return type, and an empty pack leaves no separator: as
/// in llvm-cxxfilt 22, which libc++'s `std::string(const char*)` meets.
#[test]
fn tagged_constructors_and_empty_packs_follow_llvm() {
    for (symbol, expected) in [
        (
            "_ZNSt3__16vectorIiNS_9allocatorIiEEEC2B8nn190105ILi0EEEmRKi",
            "std::__1::vector<int, std::__1::allocator<int>>::vector[abi:nn190105]<0>(unsigned long, int const&)",
        ),
        ("_ZN1AcvT_B3fooIiEEv", "A::operator int[abi:foo]<int>()"),
        ("_ZN1AC1B3fooB3barILi1EEEv", "A::A[abi:foo][abi:bar]<1>()"),
        ("_Z1fIJEEviDpT_i", "void f<>(int, int)"),
        ("_Z1fIJEEvDpT_i", "void f<>(int)"),
    ] {
        assert_eq!(bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).as_deref(), Some(expected), "{symbol}");
    }
}

/// Clang's `enable_if` attribute, which libc++'s `isnan` has, follows the
/// parameters.
#[test]
fn enable_if_attributes_follow_llvm() {
    for (symbol, expected) in [
        (
            "_ZNSt3__26__math5isnanB9nqn220100EUa9enable_ifILb1EEd",
            "std::__2::__math::isnan[abi:nqn220100](double) [enable_if:true]",
        ),
        ("_Z1fIiEUa9enable_ifIXaagtLm4ELi2EgtfL0p_Li1EEEiT_", "int f<int>(int) [enable_if:(4ul > 2) && (fp > 1)]"),
        ("_ZN1SC2IiEEUa9enable_ifILb1EET_", "S::S<int>(int) [enable_if:true]"),
        ("_ZNK1S1gEUa9enable_ifIXfL0p_EXltfL0p0_Li3EEEii", "S::g(int, int) const [enable_if:fp, fp0 < 3]"),
    ] {
        assert_eq!(bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).as_deref(), Some(expected), "{symbol}");
    }
}

/// Names from LLVM's and the C++ libraries' own objects, as llvm-cxxfilt
/// prints them.
#[test]
fn library_names_follow_llvm() {
    for (symbol, expected) in [
        // The last `_` ends the reference temporary; it is no discriminator.
        (
            "_ZGRZN4llvm5NVPTX12packed_typesEvE11PackedTypes_",
            "reference temporary for llvm::NVPTX::packed_types()::PackedTypes",
        ),
        ("_ZGRZ1gvE1x0_", "reference temporary for g()::x"),
        ("_ZZ1gvE1x_1", "g()::x"),
        ("_ZZ1gvE1x__12_", "g()::x"),
        ("_ZZ1gvE1x12", "g()::x"),
        // A constructor takes the name of a substituted class.
        ("_Z1gN1A1BENS_1CEPZNS0_C1EvEUlvE_", "g(A::B, A::C, A::B::B()::'lambda'()*)"),
        // An exception specification follows the other qualifiers.
        ("_Z1fM1SKDoFvvE", "f(void (S::*)() const noexcept)"),
        ("_Z1fM1SKDoFvvOE", "f(void (S::*)() const && noexcept)"),
        ("_Z1fPDxFvvE", "f(void (*)())"),
    ] {
        assert_eq!(bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).as_deref(), Some(expected), "{symbol}");
    }
    assert_eq!(bald_itanium_demangle::demangle_llvm(b"_ZZ1gvE1x_"), None);
}

/// Reading each argument used to copy the list of those before it: minutes for these.
#[test]
fn many_template_arguments() {
    let named = |argument: &str, count: usize| format!("_Z1fI{}EvT_T0_", argument.repeat(count));
    let short = bald_itanium_demangle::demangle_llvm(named("i", 3).as_bytes());
    assert_eq!(short.as_deref(), Some("void f<int, int, int>(int, int)"));
    // The printer gives up on lists this long.
    assert_eq!(bald_itanium_demangle::demangle_llvm(named("PFviE", 1_000_000).as_bytes()), None);
}

/// The parameters of a generic lambda leave the template arguments around it readable.
#[test]
fn levels_survive_what_a_type_reads() {
    for (symbol, expected) in [
        ("_Z1fIicEvZ1gvEUlT_E_T0_", "void f<int, char>(g()::'lambda'(auto), char)"),
        ("_Z1fIicEvPFvZ1gvEUlT_E_ET0_", "void f<int, char>(void (*)(g()::'lambda'(auto)), char)"),
        ("_Z1fIicEvZ1gvEUlTyT_E_T0_", "void f<int, char>(g()::'lambda'<typename $T>($T), char)"),
    ] {
        assert_eq!(bald_itanium_demangle::demangle_llvm(symbol.as_bytes()).as_deref(), Some(expected), "{symbol}");
    }
}

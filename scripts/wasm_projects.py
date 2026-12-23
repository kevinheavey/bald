"""The projects that difftest-wasm-projects.py builds."""

SQL = """create table t(a, b);
with recursive c(x) as (select 1 union all select x+1 from c where x < 5000) insert into t select x, x*x%97 from c;
select b, count(*), sum(a) from t group by b order by 2 desc, 1 limit 5;
select printf('%.10g', avg(a*1.5)), json_group_array(a) from t where a < 9;
create virtual table f using fts5(x);
insert into f values ('hello big world'), ('goodbye');
select highlight(f, 0, '[', ']') from f where f match 'big';
"""
LUA = ("local t = {} for i = 1, 100 do t[i] = (i * 7919) % 101 end table.sort(t) "
       "print(t[1], t[100], string.format('%5.2f', math.pi), ('abc'):rep(3, '-'):gsub('b', '%0%0')) "
       "print(pcall(error, {}), select(2, pcall(error, 'no', 0))) print(coroutine.wrap(function(x) "
       "local y = coroutine.yield(x + 1) return y end)(4), load('return 1 // 0.0')())")
JS = ("const m = new Map([[1, 'a'], [2, 'b']]); class A { #x = 3; get x() { return this.#x ** 5 } } "
      "print([...m].join(';'), new A().x, /(?<y>\\d+)-/u.exec('12-3').groups.y, 2n ** 70n, [3, 1, 2].toSorted()); "
      "try { null.x } catch (e) { print(e.message) } print(JSON.stringify({a: [1.5, 'é']}), (0.1).toFixed(20))")

WASI = "--target=wasm32-wasip1"
EMULATED = ("-D_WASI_EMULATED_SIGNAL -D_WASI_EMULATED_MMAN -D_WASI_EMULATED_PROCESS_CLOCKS -D_WASI_EMULATED_GETPID "
            "-lwasi-emulated-signal -lwasi-emulated-mman -lwasi-emulated-process-clocks -lwasi-emulated-getpid")
CC = f"$SDK/bin/clang {WASI} -fuse-ld=$LINKER/wasm-ld -Wno-unused-command-line-argument"
CXX = CC.replace("clang ", "clang++ ")
# many COMMAND FILE...: compile files side by side into the current directory.
# The objects' names include directories, since many files share a name.
MANY = """many() { local cc=$1 f o; shift; for f in "$@"; do o=${f#$SRC/}; echo "$cc -c $f -o ${o//\\//_}.o"; done |
  xargs -P "$JOBS" -d '\\n' -I{} sh -c '{}'; }
"""
CMAKE = ("cmake -G Ninja -DCMAKE_TOOLCHAIN_FILE=$SDK/share/cmake/wasi-sdk-p1.cmake "
         "-DCMAKE_EXE_LINKER_FLAGS=-fuse-ld=$LINKER/wasm-ld")

SQLITE_FLAGS = ("-DSQLITE_OMIT_LOAD_EXTENSION -DSQLITE_NOHAVE_SYSTEM -DSQLITE_ENABLE_FTS5 -DSQLITE_ENABLE_RTREE "
                "-DSQLITE_ENABLE_MATH_FUNCTIONS")
SQLITE_OUTPUT = r"\[big\] world"

CODECS = ("$SRC/zlib/*.c $SRC/zstd/lib/{common,compress,decompress}/*.c $SRC/lz4/lib/lz4{,hc}.c "
          "$SRC/brotli/c/{common,enc,dec}/*.c $FIXTURES/codecs.c")
CODEC_FLAGS = ("-I$SRC/zlib -I$SRC/zstd/lib -I$SRC/lz4/lib -I$SRC/brotli/c/include -DZ_HAVE_UNISTD_H -DZSTD_DISABLE_ASM")
LIBRARIES = ("$(ls $SRC/re2/re2/*.cc | grep -v fuzz) $SRC/re2/util/{rune,strutil}.cc $SRC/pugixml/src/pugixml.cpp "
             "$SRC/fmt/src/format.cc $SRC/simdjson/singleheader/simdjson.cpp $FIXTURES/libraries.cc")
LIBRARY_FLAGS = ("-std=c++20 -include cstdlib -I$SRC/re2 -I$SRC/pugixml/src -I$SRC/fmt/include -I$SRC/simdjson/singleheader "
                 "-I$SRC/json/single_include")

# There are no sockets, and no source of entropy, so that test fails.
MBED = "-I$SRC/mbedtls/include -DMBEDTLS_USER_CONFIG_FILE='<mbedtls-user.h>' -I$FIXTURES -D__unix__"

# Embind and the exceptions of JavaScript import names that encode types.
EM_LIBRARIES = f'''{MANY}many "em++ -O2 %s {LIBRARY_FLAGS}" {LIBRARIES}
em++ -O1 %s *.o -o out.js'''

THREADS = f'''{MANY}many "%s -O2 -g -pthread -std=c++20 -fno-exceptions -I$SRC/zstd/lib" $FIXTURES/threads.cc
many "%s -O2 -g -pthread -DZSTD_MULTITHREAD -DZSTD_DISABLE_ASM" $SRC/zstd/lib/{{common,compress,decompress}}/*.c
%s'''

ALL = ("plain", "small", "all", "loose")

PROJECTS = [
    dict(name="wasi-sqlite", sdk="wasi", needs=("sqlite",),
         steps=f"{CC} -O1 -g -DSQLITE_THREADSAFE=0 {SQLITE_FLAGS} $SRC/sqlite/{{shell,sqlite3}}.c {EMULATED} -o sqlite.wasm",
         runs=(("sqlite.wasm", (), SQL, SQLITE_OUTPUT),)),
    dict(name="wasi-sqlite-O0", sdk="wasi", needs=("sqlite",),
         steps=f"{CC} -O0 -DSQLITE_THREADSAFE=0 {SQLITE_FLAGS} $SRC/sqlite/{{shell,sqlite3}}.c {EMULATED} -o sqlite.wasm",
         runs=(("sqlite.wasm", (), SQL, SQLITE_OUTPUT),)),
    # setjmp uses exceptions, and the missing functions are stubs in a header.
    dict(name="wasi-lua", sdk="wasi", needs=("lua",),
         steps="printf '%s\\n' '#include <stdio.h>' '#include <stdlib.h>' '#define system(x) (-1)' "
               "'#define L_tmpnam 20' '#define tmpnam(x) ((char *)0)' '#define tmpfile() ((FILE *)0)' > missing.h\n"
               f"{CC} -O2 -g -include missing.h -mllvm -wasm-enable-sjlj $(ls $SRC/lua/src/*.c | grep -v /luac.c) "
               f"{EMULATED} -lsetjmp -o lua.wasm",
         runs=(("lua.wasm", ("-e", LUA), "", r"3\.14\tabbc-abbc-abbc"),)),
    dict(name="wasi-quickjs", sdk="wasi", needs=("quickjs",),
         steps=f"{CMAKE} -DCMAKE_BUILD_TYPE=RelWithDebInfo $SRC/quickjs && ninja qjs_exe",
         runs=(("qjs", ("-e", JS), "", "1180591620717411303424"),)),
    dict(name="wasi-codecs", sdk="wasi", needs=("zlib", "zstd", "lz4", "brotli"),
         steps=f'{MANY}many "{CC} -Os -msimd128 -mtail-call -mmultivalue -ffunction-sections -fdata-sections {CODEC_FLAGS}" {CODECS}\n'
               f"{CC} *.o -o codecs.wasm",
         runs=(("codecs.wasm", (), "", r"(?s)\A(\w+ \d+ good\n)+\Z"),)),
    # As a user would link them: from archives, of which much is not needed.
    dict(name="wasi-mbedtls", sdk="wasi", needs=("mbedtls",),
         steps=f'{MANY}many "{CC} -O2 -g -I$SRC/mbedtls/library {MBED}" $SRC/mbedtls/library/*.c\n'
               "$SDK/bin/llvm-ar rcs libmbed.a *.o\n"
               f"for p in test/selftest hash/generic_sum pkey/gen_key; do {CC} -O2 {MBED} "
               "$SRC/mbedtls/programs/$p.c libmbed.a -o ${p#*/}.wasm; done",
         runs=(("selftest.wasm", (), "", r"Executed \d+ test suites"),)),
    dict(name="wasi-libraries", sdk="wasi", needs=("json", "fmt", "re2", "pugixml", "simdjson"),
         steps=f'{MANY}many "{CXX} -O2 -fwasm-exceptions {LIBRARY_FLAGS}" {LIBRARIES}\n'
               f"{CXX} -fwasm-exceptions *.o -lunwind -o libraries.wasm",
         runs=(("libraries.wasm", (), "", "simdjson: 60 1000"),)),
    dict(name="wasi-wabt", sdk="wasi", needs=("wabt", "picosha2"),
         steps=f"{CMAKE} -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTS=OFF -DBUILD_LIBWASM=OFF -DUSE_INTERNAL_SHA256=ON "
               "-DBUILD_WASM2C=OFF -DWITH_WASI=OFF -DCMAKE_CXX_FLAGS=-I$SRC/picosha2 $SRC/wabt && ninja wat2wasm wasm-interp wasm-decompile",
         runs=(("wat2wasm", ("--help",), "", "--enable-memory64"),)),
    dict(name="rust-ripgrep", sdk="rust", needs=("ripgrep",),
         steps="cargo build --release --locked --manifest-path $SRC/ripgrep/Cargo.toml --target wasm32-wasip1",
         runs=(("rg.wasm", ("-n", "-i", "LINK(er)?", "-"), "a\nthe linker\nblink\n", "2:the linker\n3:blink"),)),
    dict(name="rust-ripgrep-debug", sdk="rust", needs=("ripgrep",),
         steps="cargo build --locked --manifest-path $SRC/ripgrep/Cargo.toml --target wasm32-wasip1",
         runs=(("rg.wasm", ("-n", "-i", "LINK(er)?", "-"), "a\nthe linker\nblink\n", "2:the linker\n3:blink"),)),
    dict(name="rust-wasm-tools", sdk="rust", needs=("wasm-tools",),
         steps="cargo build --release --locked --manifest-path $SRC/wasm-tools/Cargo.toml --target wasm32-wasip1",
         runs=(("wasm-tools.wasm", ("print", "-"), '(module (func (export "f") (result i32) i32.const 7))',
                r"i32\.const 7"),)),
    dict(name="rust-boa", sdk="rust", needs=("boa",),
         steps="cargo build --locked --manifest-path $SRC/boa/Cargo.toml -p boa_wasm --target wasm32-unknown-unknown",
         runs=()),
    # Rust's copy of wasi-libc lacks _CLOCK_PROCESS_CPUTIME_ID.
    dict(name="rust-python", sdk="rust", needs=("RustPython",),
         steps="cargo rustc --release --locked --manifest-path $SRC/RustPython/Cargo.toml --target wasm32-wasip1 "
               "--no-default-features --features freeze-stdlib,stdlib --bin rustpython -- -Clink-arg=--allow-undefined",
         runs=(("rustpython.wasm", ("-S", "-c", "import json, re; print(json.dumps({'a': [1, 2.5]}), re.sub('b+', 'x', 'abbc'), "
                                    "2**100, sorted('linker'))"), "", "1267650600228229401496703205376"),)),
    dict(name="em-sqlite", sdk="emscripten", needs=("sqlite",),
         steps=f"emcc -O1 -g {SQLITE_FLAGS} -DSQLITE_THREADSAFE=0 $SRC/sqlite/{{shell,sqlite3}}.c "
               "-sALLOW_MEMORY_GROWTH -sSTACK_SIZE=1MB -o out.js",
         finish="-O1 -g -sALLOW_MEMORY_GROWTH -sSTACK_SIZE=1MB", runs=(("out.wasm", (), SQL, SQLITE_OUTPUT),)),
    # longjmp goes through JavaScript here, with an import for each type of call.
    dict(name="em-lua", sdk="emscripten", needs=("lua",),
         steps="emcc -O0 $(ls $SRC/lua/src/*.c | grep -v /luac.c) -o out.js",
         runs=(("out.wasm", ("-e", LUA), "", r"3\.14\tabbc-abbc-abbc"),)),
    dict(name="em-codecs64", sdk="emscripten", needs=("zlib", "zstd", "lz4", "brotli"),
         steps=f'{MANY}many "emcc -Os -sMEMORY64 {CODEC_FLAGS}" {CODECS}\n'
               "emcc -sMEMORY64 -sALLOW_MEMORY_GROWTH *.o -o out.js",
         finish="-sMEMORY64 -sALLOW_MEMORY_GROWTH", runs=(("out.wasm", (), "", r"(?s)\A(\w+ \d+ good\n)+\Z"),)),
    dict(name="em-libraries-js", sdk="emscripten", needs=("json", "fmt", "re2", "pugixml", "simdjson"),
         steps=EM_LIBRARIES % ("-fexceptions", "-fexceptions"),
         finish="-O1 -fexceptions", runs=(("out.wasm", (), "", "simdjson: 60 1000"),)),
    dict(name="em-libraries", sdk="emscripten", needs=("json", "fmt", "re2", "pugixml", "simdjson"),
         steps=EM_LIBRARIES % ("-g -fwasm-exceptions", "-g -fwasm-exceptions"),
         finish="-O1 -g -fwasm-exceptions", runs=(("out.wasm", (), "", "simdjson: 60 1000"),)),
    # `-r` twice, the second time by Bald, as LLD cannot read what it writes there: the `name`
    # section has fewer names than it says. The program shows whether Bald's file is right.
    dict(name="wasi-partial", sdk="wasi", needs=("json", "fmt", "re2", "pugixml", "simdjson"),
         steps=f'{MANY}many "{CXX} -O1 -g -fwasm-exceptions {LIBRARY_FLAGS}" {LIBRARIES}\n'
               "$LINKER/wasm-ld -r *re2*.o -o re2.obj\n"
               "for l in '' --no-incremental; do $BALD $l -r *re2*.o -o bald.obj; "
               "$BALD $l -r $(ls *.o | grep -v re2) bald.obj -o all.obj; "
               f"{CXX} -fwasm-exceptions all.obj -lunwind -o libraries.wasm; done",
         runs=(("libraries.wasm", (), "", "simdjson: 60 1000"),)),
    # Node has no thread-spawn for WASI, so only Emscripten's threads run.
    dict(name="wasi-threads", sdk="wasi", needs=("zstd",),
         steps=THREADS % (CXX.replace("wasip1", "wasip1-threads"), CC.replace("wasip1", "wasip1-threads"),
                          CXX.replace("wasip1", "wasip1-threads") + " -pthread *.o -o out.wasm")),
    # `__wasm_init_tls` sets the address of a thread-local variable in a function that LLD adds
    # and Bald does not. Until the first thread calls that too, LLD's address there is only an offset.
    dict(name="em-threads", sdk="emscripten", needs=("zstd",), differs=ALL,
         wrong="not written to imported memory|before the thread-local block",
         steps=THREADS % ("em++", "emcc", "em++ -pthread *.o -sPROXY_TO_PTHREAD -sEXIT_RUNTIME -sINITIAL_MEMORY=256MB -o out.js"),
         finish="-pthread -sPROXY_TO_PTHREAD -sEXIT_RUNTIME -sINITIAL_MEMORY=256MB",
         runs=(("out.wasm", (), "", r"threads 4 4 3428 7\nzstd 1 1"),)),
    dict(name="rust-ripgrep-threads", sdk="rust", needs=("ripgrep",),
         steps="cargo build --release --locked --manifest-path $SRC/ripgrep/Cargo.toml --target wasm32-wasip1-threads"),
    # The main module takes functions, data and vtables from the shared one. With
    # --no-merge-data-segments, LLD's shared module has wrong addresses of merged strings.
    dict(name="em-shared", sdk="emscripten", needs=("json", "fmt", "re2", "pugixml", "simdjson"), unsupported="unsupported option", differs=("all", "loose"),
         steps=f'''{MANY}many "em++ -O1 -fPIC -fwasm-exceptions {LIBRARY_FLAGS}" {LIBRARIES}
em++ -O1 -fwasm-exceptions -sSIDE_MODULE=1 $(ls *.o | grep -v libraries.cc) -o side.wasm
em++ -O1 -fwasm-exceptions -sMAIN_MODULE=1 *libraries.cc.o side.wasm -o out.js''',
         finish="-O1 -fwasm-exceptions -sMAIN_MODULE=1 -sERROR_ON_UNDEFINED_SYMBOLS=0", beside=("side.wasm",),
         runs=(("out.wasm", (), "", "simdjson: 60 1000"),)),
    # emcc allows extended constants, with which LLD needs no function to set the addresses.
    # Bald still writes `__wasm_apply_global_relocs`.
    dict(name="em-shared64", sdk="emscripten", needs=("zlib", "zstd", "lz4", "brotli"), unsupported="unsupported option",
         differs=ALL, steps=f'''{MANY}many "emcc -Os -g -fPIC -sMEMORY64 {CODEC_FLAGS}" {CODECS}
emcc -g -sMEMORY64 -sSIDE_MODULE=1 $(ls *.o | grep -v codecs.c) -o side.wasm
emcc -g -sMEMORY64 -sMAIN_MODULE=1 -sALLOW_MEMORY_GROWTH *codecs.c.o side.wasm -o out.js''',
         finish="-g -sMEMORY64 -sMAIN_MODULE=1 -sALLOW_MEMORY_GROWTH -sERROR_ON_UNDEFINED_SYMBOLS=0", beside=("side.wasm",),
         runs=(("out.wasm", (), "", r"(?s)\A(\w+ \d+ good\n)+\Z"),)),
    dict(name="em-shared-threads", sdk="emscripten", needs=("zstd",), unsupported="unsupported option",
         differs=ALL,
         steps=THREADS % ("em++ -fPIC", "emcc -fPIC", "em++ -pthread -sSIDE_MODULE=1 zstd*.o -o side.wasm") + '''
em++ -pthread -sMAIN_MODULE=1 -sPROXY_TO_PTHREAD -sEXIT_RUNTIME -sINITIAL_MEMORY=256MB *threads.cc.o side.wasm -o out.js''',
         finish="-pthread -sMAIN_MODULE=1 -sPROXY_TO_PTHREAD -sEXIT_RUNTIME -sINITIAL_MEMORY=256MB "
                "-sERROR_ON_UNDEFINED_SYMBOLS=0", beside=("side.wasm",),
         runs=(("out.wasm", (), "", r"threads 4 4 3428 7\nzstd 1 1"),)),
]

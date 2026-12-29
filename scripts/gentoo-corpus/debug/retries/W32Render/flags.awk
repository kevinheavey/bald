/DW_AT_producer/ {
    opt = debug = ""
    for (i=1; i<=NF; i++) {
        if ($i ~ /^-O/) opt = $i
        if ($i ~ /^-g/) debug = $i
    }
    if (opt != "-O0" || debug != "-g") {
        print "unexpected producer", $0
        bad++
    }
    count++
}
END {
    print count, "producers,", bad+0, "invalid"
    if (!count || bad) exit 1
}
